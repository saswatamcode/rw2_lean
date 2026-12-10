import Prw.Basic

/-
Native histogram constraints stated on `io.prometheus.write.v2.Histogram`
in `prompb/io/prometheus/write/v2/types.proto` (the spec's schema source of truth).

Custom-bucket upper bounds are modeled as an ordered `Int` carrier so
"monotonically increasing" is a mathematical statement. Sample values stay
IEEE bit patterns, because the stale marker is a specific bit pattern.
-/

namespace Prw

inductive ResetHint where
  | unspecified
  | yes
  | no
  | gauge
deriving DecidableEq, Repr, Inhabited

inductive Count where
  | int (n : Nat)
  | float (bits : FloatBits)
deriving DecidableEq, Repr

structure BucketSpan where
  offset : Int
  length : Nat
deriving DecidableEq, Repr, Inhabited

def spanWF (s : BucketSpan) : Bool :=
  isInt32 s.offset && isUInt32 s.length

/-- Walk spans the way Prometheus does: `offset` is the gap from the current
index (or the start index for the first span), then `length` consecutive buckets. -/
def emitFrom (idx : Int) : List BucketSpan → List Int
  | [] => []
  | { offset, length } :: rest =>
    (List.range length).map (fun i => idx + offset + Int.ofNat i) ++
      emitFrom (idx + offset + Int.ofNat length) rest

def spanLength : List BucketSpan → Nat
  | [] => 0
  | s :: rest => s.length + spanLength rest

theorem emitFrom_length (idx : Int) (spans : List BucketSpan) :
    (emitFrom idx spans).length = spanLength spans := by
  induction spans generalizing idx with
  | nil => rfl
  | cons s rest ih =>
    cases s with
    | mk offset length =>
      simp [emitFrom, spanLength, List.length_append, List.length_map, List.length_range, ih]

def deltasNonneg : List Int → Bool
  | xs => go 0 xs
where
  go (prev : Int) : List Int → Bool
    | [] => true
    | d :: rest =>
      let next := prev + d
      (0 ≤ next) && go next rest

def countIsFloat : Option Count → Bool
  | some (.float _) => true
  | _ => false

def countIsInt : Option Count → Bool
  | some (.int _) => true
  | _ => false

def countWireOK : Option Count → Bool
  | none => true
  | some (.int n) => isUInt64 n
  | some (.float _) => true

/-- Either integer deltas or float absolute counts, and the span lengths
must cover that array. Absolute integer buckets reconstructed from deltas
must stay non-negative. -/
def sideWF (count : Option Count) (spans : List BucketSpan)
    (deltas : List Int) (counts : List FloatBits) : Bool :=
  spans.all spanWF &&
    let len := spanLength spans
    let deltasUsed := !deltas.isEmpty
    let countsUsed := !counts.isEmpty
    (!deltasUsed && !countsUsed && len == 0) ||
      (deltasUsed && !countsUsed && deltas.length == len &&
        deltas.all isInt64 && deltasNonneg deltas && !countIsFloat count) ||
      (countsUsed && !deltasUsed && counts.length == len && !countIsInt count)

/-- Proto: valid schemas are `-53` (custom buckets) and `-4 ≤ n ≤ 8`. -/
def schemaOK (s : Int) : Bool :=
  s == -53 || (-4 ≤ s && s ≤ 8)

def strictlyIncreasingInts : List Int → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasingInts (b :: rest)

def indicesInCustom (spans : List BucketSpan) (nBounds : Nat) : Bool :=
  (emitFrom 0 spans).all fun idx => 0 ≤ idx && idx ≤ Int.ofNat nBounds

def zeroUnused : Option Count → Bool
  | none => true
  | some (.int 0) => true
  | _ => false

structure Histogram where
  count : Option Count
  sum : FloatBits
  schema : Int
  zeroThreshold : FloatBits
  zeroCount : Option Count
  negativeSpans : List BucketSpan
  negativeDeltas : List Int
  negativeCounts : List FloatBits
  positiveSpans : List BucketSpan
  positiveDeltas : List Int
  positiveCounts : List FloatBits
  resetHint : ResetHint
  timestamp : Int
  /-- Custom-bucket upper bounds. Ordered `Int` model of the float64 field. -/
  customValues : List Int
  startTimestamp : Int
deriving DecidableEq, Repr

/-- Schema `-53`: negative buckets and the zero bucket are unused, bounds are
strictly increasing, and positive span indexes land in `0 .. customValues.length`
(the last index is the implicit `+Inf` bucket). -/
def customLayoutOK (h : Histogram) : Bool :=
  h.negativeSpans.isEmpty &&
    h.negativeDeltas.isEmpty &&
    h.negativeCounts.isEmpty &&
    zeroUnused h.zeroCount &&
    strictlyIncreasingInts h.customValues &&
    indicesInCustom h.positiveSpans h.customValues.length

def histogramWF (h : Histogram) : Bool :=
  schemaOK h.schema &&
    isInt32 h.schema &&
    isInt64 h.timestamp &&
    isInt64 h.startTimestamp &&
    countWireOK h.count &&
    countWireOK h.zeroCount &&
    sideWF h.count h.negativeSpans h.negativeDeltas h.negativeCounts &&
    sideWF h.count h.positiveSpans h.positiveDeltas h.positiveCounts &&
    if h.schema == -53 then customLayoutOK h else h.customValues.isEmpty

def Histogram.bare (timestamp startTimestamp : Int) : Histogram where
  count := some (.int 0)
  sum := 0
  schema := 0
  zeroThreshold := 0
  zeroCount := some (.int 0)
  negativeSpans := []
  negativeDeltas := []
  negativeCounts := []
  positiveSpans := []
  positiveDeltas := []
  positiveCounts := []
  resetHint := .unspecified
  timestamp := timestamp
  customValues := []
  startTimestamp := startTimestamp

/-- The spec does not constrain `ResetHint`. -/
theorem reset_hint_irrelevant (h : Histogram) (r : ResetHint) :
    histogramWF { h with resetHint := r } = histogramWF h := by
  rfl

theorem schema_bounds :
    schemaOK (-4) = true ∧ schemaOK 8 = true ∧ schemaOK (-53) = true ∧
      schemaOK (-5) = false ∧ schemaOK 9 = false ∧ schemaOK (-54) = false := by
  decide

theorem emit_first_span_example :
    emitFrom 0 [{ offset := 0, length := 2 }] = [0, 1] := by
  decide

theorem negative_leading_delta_rejected : deltasNonneg [-1] = false := by
  decide

theorem delta_may_touch_zero : deltasNonneg [1, -1] = true := by
  decide

end Prw
