import Prw.Basic
import Prw.Histogram

/-
Normative shape of `io.prometheus.write.v2.Request`.

`OrderReading.weak` is "sorted, older first" read as non-decreasing.
`OrderReading.strict` is the same sentence read as strictly increasing.
`Inconsistencies.timestamp_order_readings_disagree` shows these are not equivalent,
so validity is parameterized instead of silently picking one.
-/

namespace Prw

inductive OrderReading where
  | weak
  | strict
deriving DecidableEq, Repr, Inhabited

def timestampsOK : OrderReading → List Int → Bool
  | .weak => nondecreasing
  | .strict => strictlyIncreasing

structure Label where
  name : String
  value : String
deriving DecidableEq, Repr, Inhabited

structure Sample where
  value : FloatBits
  timestamp : Int
  startTimestamp : Int
deriving DecidableEq, Repr, Inhabited

structure Exemplar where
  labelRefs : List Nat
  value : FloatBits
  timestamp : Int
deriving DecidableEq, Repr, Inhabited

structure Metadata where
  type : MetricType
  helpRef : Nat
  unitRef : Nat
deriving DecidableEq, Repr, Inhabited

structure TimeSeries where
  labelRefs : List Nat
  samples : List Sample
  histograms : List Histogram
  exemplars : List Exemplar
  metadata : Metadata
deriving DecidableEq, Repr

structure Request where
  symbols : List String
  timeseries : List TimeSeries
deriving DecidableEq, Repr

def Sample.ofTs (timestamp : Int) (startTimestamp : Int := 0) (value : FloatBits := 0) : Sample where
  value := value
  timestamp := timestamp
  startTimestamp := startTimestamp

def Exemplar.make (labelRefs : List Nat) (timestamp : Int) (value : FloatBits := 0) : Exemplar where
  labelRefs := labelRefs
  value := value
  timestamp := timestamp

/-- Resolve a flat `[name, value, name, value, ...]` ref list. Fails on an odd
length or an out-of-range ref. Empty strings are resolved; series-label rules
reject them later, exemplar labels do not (the spec only forbids empty names
on the series label set). -/
def resolvePairs (symbols : List String) : List Nat → Option (List Label)
  | [] => some []
  | [_] => none
  | n :: v :: rest =>
    if refInRange symbols n && refInRange symbols v then
      match symbols[n]?, symbols[v]?, resolvePairs symbols rest with
      | some name, some value, some ls => some ({ name, value } :: ls)
      | _, _, _ => none
    else
      none

def pairsStrictlySorted : List Label → Bool
  | [] | [_] => true
  | a :: b :: rest => a.name < b.name && pairsStrictlySorted (b :: rest)

def pairsNonempty (ls : List Label) : Bool :=
  ls.all fun l => !(l.name == "") && !(l.value == "")

def hasLeLabel (ls : List Label) : Bool :=
  ls.any fun l => l.name == "le"

def metricName (labels : List Label) : String :=
  (List.findSome? (fun l => if l.name == "__name__" then some l.value else none) labels).getD ""

def optionSat {α : Type} (o : Option α) (d : α) (p : α → Bool) : Bool :=
  o.isSome && p (o.getD d)

def sampleWF (s : Sample) : Bool :=
  isInt64 s.timestamp && isInt64 s.startTimestamp

def samplesWF (order : OrderReading) (ss : List Sample) : Bool :=
  ss.all sampleWF && timestampsOK order (ss.map fun s => s.timestamp)

def histogramsOrdered (order : OrderReading) (hs : List Histogram) : Bool :=
  hs.all histogramWF && timestampsOK order (hs.map fun h => h.timestamp)

def exemplarWF (symbols : List String) (e : Exemplar) : Bool :=
  isInt64 e.timestamp &&
    optionSat (resolvePairs symbols e.labelRefs) [] pairsStrictlySorted

def exemplarsWF (symbols : List String) (es : List Exemplar) : Bool :=
  es.all (exemplarWF symbols)

def metaRefsInRange (symbols : List String) (m : Metadata) : Bool :=
  refInRange symbols m.helpRef && refInRange symbols m.unitRef

/-- A series that carries only metadata is forbidden. Exemplars count in `none`. -/
def hasPayload (ts : TimeSeries) : Bool :=
  !(ts.samples.isEmpty && ts.histograms.isEmpty && ts.exemplars.isEmpty)

/-- Samples and histograms MUST NOT appear on the same `TimeSeries`. -/
def payloadExclusive (ts : TimeSeries) : Bool :=
  ts.samples.isEmpty || ts.histograms.isEmpty

def baseSeries (order : OrderReading) (symbols : List String) (ts : TimeSeries)
    (labels : List Label) : Bool :=
  payloadExclusive ts &&
    (pairsStrictlySorted labels &&
      pairsNonempty labels &&
      samplesWF order ts.samples &&
      histogramsOrdered order ts.histograms &&
      exemplarsWF symbols ts.exemplars &&
      metaRefsInRange symbols ts.metadata &&
      hasPayload ts)

/-- `stateless` additions: attached exemplars, a real metric type, no classic
`le` float buckets, and histogram types carried as `Histogram` messages. -/
def statelessAdds (labels : List Label) (ts : TimeSeries) : Bool :=
  (!ts.samples.isEmpty || !ts.histograms.isEmpty) &&
    ts.metadata.type != .unspecified &&
    !(hasLeLabel labels && !ts.samples.isEmpty) &&
    !((ts.metadata.type == .histogram || ts.metadata.type == .gaugeHistogram) &&
        !ts.samples.isEmpty)

def summarySumOrCount (name : String) : Bool :=
  name.endsWith "_sum" || name.endsWith "_count"

def needsSampleStart (ty : MetricType) (name : String) : Bool :=
  match ty with
  | .counter | .histogram => true
  | .summary => summarySumOrCount name
  | _ => false

/-- Stale float samples are exempt. No histogram field is named as a stale
marker, so no histogram takes this exemption. See
`Inconsistencies.stale_histogram_must_has_no_legal_carrier`. -/
def sampleStartOK (ty : MetricType) (name : String) (s : Sample) : Bool :=
  if needsSampleStart ty name && !isStaleBits s.value then s.startTimestamp != 0 else true

def histogramStartOK (ty : MetricType) (h : Histogram) : Bool :=
  if ty == .counter || ty == .histogram then h.startTimestamp != 0 else true

def startAdds (labels : List Label) (ts : TimeSeries) : Bool :=
  let name := metricName labels
  ts.samples.all (sampleStartOK ts.metadata.type name) &&
    ts.histograms.all (histogramStartOK ts.metadata.type)

def modeAdds : Mode → List Label → TimeSeries → Bool
  | .none, _, _ => true
  | .stateless, labels, ts => statelessAdds labels ts
  | .statelessSt, labels, ts => statelessAdds labels ts && startAdds labels ts

def timeSeriesWF (mode : Mode) (order : OrderReading) (symbols : List String)
    (ts : TimeSeries) : Bool :=
  optionSat (resolvePairs symbols ts.labelRefs) [] fun labels =>
    baseSeries order symbols ts labels && modeAdds mode labels ts

def requestWF (mode : Mode) (order : OrderReading) (r : Request) : Bool :=
  symbolsWF r.symbols && r.timeseries.all (timeSeriesWF mode order r.symbols)

def seriesLabelsUnique : List TimeSeries → Bool
  | [] => true
  | t :: rest =>
    (rest.all fun u => !(t.labelRefs == u.labelRefs)) && seriesLabelsUnique rest

abbrev labelSetsUnique (r : Request) : Bool :=
  seriesLabelsUnique r.timeseries

/-- Same label set carries float samples and histograms, either on one series
or split across two. The split is what the spec's mix rule requires. -/
def MixesFloatAndHistogram (r : Request) : Prop :=
  ∃ ts, ts ∈ r.timeseries ∧ ts.samples ≠ [] ∧
    ∃ tu, tu ∈ r.timeseries ∧ ts.labelRefs = tu.labelRefs ∧ tu.histograms ≠ []

def mixesFloatAndHistogram (r : Request) : Bool :=
  r.timeseries.any fun ts =>
    !ts.samples.isEmpty &&
      r.timeseries.any fun tu =>
        ts.labelRefs == tu.labelRefs && !tu.histograms.isEmpty

def countOf (r : Request) (f : TimeSeries → Nat) : Nat :=
  r.timeseries.foldl (fun n ts => n + f ts) 0

def countSamples (r : Request) : Nat :=
  countOf r fun ts => ts.samples.length

def countHistograms (r : Request) : Nat :=
  countOf r fun ts => ts.histograms.length

def countExemplars (r : Request) : Nat :=
  countOf r fun ts => ts.exemplars.length

theorem payloadExclusive_iff (ts : TimeSeries) (h : payloadExclusive ts = true) :
    ts.samples = [] ∨ ts.histograms = [] := by
  have h' := bool_or_elim h
  cases h' with
  | inl hs => exact Or.inl (isEmpty_eq_true_iff.mp hs)
  | inr hh => exact Or.inr (isEmpty_eq_true_iff.mp hh)

theorem timeSeriesWF_exclusive
    {mode : Mode} {order : OrderReading} {symbols : List String} {ts : TimeSeries}
    (h : timeSeriesWF mode order symbols ts = true) :
    ts.samples = [] ∨ ts.histograms = [] := by
  unfold timeSeriesWF optionSat at h
  obtain ⟨_, hp⟩ := bool_and_elim h
  obtain ⟨hbase, _⟩ := bool_and_elim hp
  exact payloadExclusive_iff ts (bool_and_elim hbase).1

theorem requestWF_mem
    {mode : Mode} {order : OrderReading} {r : Request} {ts : TimeSeries}
    (h : requestWF mode order r = true) (hm : ts ∈ r.timeseries) :
    timeSeriesWF mode order r.symbols ts = true := by
  unfold requestWF at h
  obtain ⟨_, hall⟩ := bool_and_elim h
  exact (List.all_eq_true).mp hall ts hm

theorem timeSeriesWF_of_modeAdds
    {m1 m2 : Mode} {order : OrderReading} {symbols : List String} {ts : TimeSeries}
    (himp : ∀ labels, modeAdds m1 labels ts = true → modeAdds m2 labels ts = true)
    (h : timeSeriesWF m1 order symbols ts = true) :
    timeSeriesWF m2 order symbols ts = true := by
  unfold timeSeriesWF optionSat at h ⊢
  obtain ⟨hsome, hp⟩ := bool_and_elim h
  obtain ⟨hbase, hmode⟩ := bool_and_elim hp
  exact bool_and_intro hsome (bool_and_intro hbase (himp _ hmode))

theorem modeAdds_st_imp_stateless (labels : List Label) (ts : TimeSeries) :
    modeAdds .statelessSt labels ts = true → modeAdds .stateless labels ts = true := by
  intro h
  simp only [modeAdds] at h ⊢
  exact (bool_and_elim h).1

theorem modeAdds_stateless_imp_none (labels : List Label) (ts : TimeSeries) :
    modeAdds .stateless labels ts = true → modeAdds .none labels ts = true := by
  intro _
  simp only [modeAdds]

theorem requestWF_mono
    {m1 m2 : Mode} {order : OrderReading} {r : Request}
    (hseries : ∀ ts, timeSeriesWF m1 order r.symbols ts = true →
      timeSeriesWF m2 order r.symbols ts = true)
    (h : requestWF m1 order r = true) : requestWF m2 order r = true := by
  unfold requestWF at h ⊢
  obtain ⟨hsym, hall⟩ := bool_and_elim h
  apply bool_and_intro hsym
  rw [List.all_eq_true] at hall ⊢
  intro ts hmem
  exact hseries ts (hall ts hmem)

/-- `stateless-st` adds start-timestamp obligations on top of `stateless`. -/
theorem statelessSt_implies_stateless
    {order : OrderReading} {r : Request}
    (h : requestWF .statelessSt order r = true) :
    requestWF .stateless order r = true :=
  requestWF_mono
    (fun ts hts => timeSeriesWF_of_modeAdds (fun labels => modeAdds_st_imp_stateless labels ts) hts) h

/-- `stateless` adds obligations on top of `none`. -/
theorem stateless_implies_none
    {order : OrderReading} {r : Request}
    (h : requestWF .stateless order r = true) :
    requestWF .none order r = true :=
  requestWF_mono
    (fun ts hts =>
      timeSeriesWF_of_modeAdds (fun labels => modeAdds_stateless_imp_none labels ts) hts) h

theorem seriesLabelsUnique_pairwise :
    ∀ l, seriesLabelsUnique l = true →
      List.Pairwise (fun a b => a.labelRefs ≠ b.labelRefs) l
  | [], _ => .nil
  | t :: rest, h => by
    unfold seriesLabelsUnique at h
    obtain ⟨hall, hrest⟩ := bool_and_elim h
    refine .cons ?_ (seriesLabelsUnique_pairwise rest hrest)
    intro u hu heq
    have hdiff : (!(t.labelRefs == u.labelRefs)) = true :=
      (List.all_eq_true).mp hall u hu
    have hb : (t.labelRefs == u.labelRefs) = true := by
      simpa using (beq_of_eq heq)
    rw [hb] at hdiff
    simp at hdiff

theorem mixes_spec {r : Request} (h : mixesFloatAndHistogram r = true) :
    MixesFloatAndHistogram r := by
  unfold mixesFloatAndHistogram at h
  obtain ⟨ts, hts, hp⟩ := (List.any_eq_true).mp h
  obtain ⟨hs, hinner⟩ := bool_and_elim hp
  obtain ⟨tu, htu, hq⟩ := (List.any_eq_true).mp hinner
  obtain ⟨heq, hh⟩ := bool_and_elim hq
  refine ⟨ts, hts, ?_, tu, htu, eq_of_beq heq, ?_⟩
  · intro hempty
    have : ts.samples.isEmpty = true := isEmpty_eq_true_iff.mpr hempty
    rw [this] at hs
    simp at hs
  · intro hempty
    have : tu.histograms.isEmpty = true := isEmpty_eq_true_iff.mpr hempty
    rw [this] at hh
    simp at hh

/-- A valid request cannot be a legal mixed float/histogram encoding and have
distinct label sets. The spec requires the mixed encoding ("a separate
`TimeSeries` message MUST be used") and the schema comment says `timeseries`
is an array of distinct series. -/
theorem split_must_contradicts_distinct_comment
    {mode : Mode} {order : OrderReading} {r : Request}
    (hv : requestWF mode order r = true)
    (hm : MixesFloatAndHistogram r)
    (hu : labelSetsUnique r = true) : False := by
  obtain ⟨ts, hts, hsamp, tu, htu, heq, hhist⟩ := hm
  have hex_ts := timeSeriesWF_exclusive (requestWF_mem hv hts)
  have hex_tu := timeSeriesWF_exclusive (requestWF_mem hv htu)
  have htsH : ts.histograms = [] := by
    cases hex_ts with
    | inl h => exact (hsamp h).elim
    | inr h => exact h
  have htuS : tu.samples = [] := by
    cases hex_tu with
    | inl h => exact h
    | inr h => exact (hhist h).elim
  have hne : ts ≠ tu := by
    intro heqts
    have : tu.histograms = [] := by simpa [heqts] using htsH
    exact hhist this
  have hpair := seriesLabelsUnique_pairwise r.timeseries hu
  have hR := pairwise_on_mem hpair hts htu hne
  cases hR with
  | inl h => exact h heq
  | inr h => exact h heq.symm

end Prw
