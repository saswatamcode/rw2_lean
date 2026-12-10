import Prw.Basic
import Prw.Request
import Prw.Http
import Prw.Examples

/-
Sentences of Remote-Write 2.0-rc.7 that cannot be true together, and
obligations whose scope does not cover the cases they create.

Each theorem is one finding. The docstring quotes the two sides.
-/

namespace Prw

/-- Finding: "on a 2xx, a missing Written header means 0" includes 202, and
"MUST NOT assume that on 202" denies it. 202 is a 2xx (`accepted_is_2xx`). -/
theorem written_header_rules_are_inconsistent :
    ¬ ∃ i : WrittenInterp, literalMissingMeansZero i ∧ mustNotAssumeZeroOn202 i := by
  intro ⟨i, hlit, h202⟩
  have hzero := hlit .accepted (Or.inl accepted_is_2xx)
  exact h202 hzero

/-- Dropping 202 from the 2xx clause satisfies the MUST NOT and still maps
204 and 400 to zero. It does not satisfy the literal "every 2xx" sentence. -/
theorem repaired_interp_obeys_202_and_keeps_204 :
    mustNotAssumeZeroOn202 repairedInterp ∧
      repairedInterp .noContent = some 0 ∧
      repairedInterp .badRequest = some 0 ∧
      repairedInterp .accepted = none ∧
      ¬ literalMissingMeansZero repairedInterp := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp [repairedInterp, is2xx, is4xx] at h
  · rfl
  · rfl
  · rfl
  · intro h
    have := h .accepted (Or.inl accepted_is_2xx)
    simp [repairedInterp, is2xx, is4xx] at this

/-- Finding: a synchronous 2xx means every sent element was written
("MUST NOT return a 2xx if any piece was not written"). A missing Written
header means the count is 0. On a non-empty batch those counts differ.
The 202 carve-out does not touch 200. -/
theorem sync_success_and_missing_header_disagree
    {sent : Nat} (h : 0 < sent) :
    writtenOnSyncSuccess sent ≠ writtenOnMissingHeader := by
  intro heq
  simp [writtenOnSyncSuccess, writtenOnMissingHeader] at heq
  omega

theorem gauge_sync_success_disagrees_with_missing_sample_header :
    0 < countSamples Examples.gaugeRequest ∧
      writtenOnSyncSuccess (countSamples Examples.gaugeRequest) ≠ writtenOnMissingHeader := by
  have h : 0 < countSamples Examples.gaugeRequest := by native_decide
  exact ⟨h, sync_success_and_missing_header_disagree h⟩

/-- Treating that 200 as 415 agrees with count 0 and disagrees with success. -/
theorem reclassify_as_415_agrees_with_zero_not_with_success :
    writtenOn415 = writtenOnMissingHeader ∧
      successRetry suspectV1Receiver = some .doNot ∧
      brokenRetry suspectV1Receiver = some .as415 ∧
      successRetry suspectV1Receiver ≠ brokenRetry suspectV1Receiver := by
  native_decide

/-- Finding: the label set SHOULD contain `__name__`, and label names beginning
with `__` SHOULD NOT be used. No label set follows both recommendations.
`__name__` matches the legacy label regex, so the regex does not carve it out. -/
def recommendsMetricName (labels : List Label) : Prop :=
  ∃ l ∈ labels, l.name = "__name__"

def recommendsNoReservedPrefix (labels : List Label) : Prop :=
  ∀ l ∈ labels, hasDunderPrefix l.name = false

theorem metric_name_recommendation_conflicts_with_reserved_prefix :
    ¬ ∃ labels : List Label,
      recommendsMetricName labels ∧ recommendsNoReservedPrefix labels := by
  intro ⟨labels, ⟨l, hl, hname⟩, hres⟩
  have hpre := hres l hl
  rw [hname] at hpre
  have : hasDunderPrefix "__name__" = true := by native_decide
  rw [this] at hpre
  cases hpre

/-- Finding: the schema comment says `timeseries` is an array of distinct
series. The prose MUST says a series that mixes float samples and histograms
uses a separate `TimeSeries`. Any valid mixed request therefore has a repeated
label set, in every mode. -/
theorem distinct_comment_rejects_every_valid_mixed_request
    {mode : Mode} {order : OrderReading} {r : Request}
    (hv : requestWF mode order r = true)
    (hm : mixesFloatAndHistogram r = true) :
    labelSetsUnique r = false := by
  cases h : labelSetsUnique r
  · rfl
  · exact False.elim (split_must_contradicts_distinct_comment hv (mixes_spec hm) h)

theorem mixed_encoding_is_possible :
    requestWF .statelessSt .weak Examples.mixedTwo = true ∧
      mixesFloatAndHistogram Examples.mixedTwo = true ∧
      labelSetsUnique Examples.mixedTwo = false := by
  native_decide

/-- Finding: "any 2.x receiver MUST be able to read any 2.x sender" is false
of a receiver the modes section permits: one that accepts only `stateless-st`.
`none` is a 2.x mode. -/
theorem semver_claim_contradicts_mode_permission :
    permitted stOnly ∧ ¬ readsEverySender stOnly := by
  constructor
  · refine Or.inr (Or.inr ?_)
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · rfl
    · rfl
  · intro h
    have hnone := h .none
    have : stOnly.accepts .none = false := rfl
    rw [this] at hnone
    cases hnone

/-- Finding: senders MUST retry every 5xx, but receivers MUST be idempotent
only when that 5xx is a partial-write retry. A commit followed by 500 is
retried and is not required to be idempotent. -/
theorem retry_without_idempotency :
    senderMustRetry committedThen500 ∧
      committedThen500.committed = true ∧
      ¬ receiverMustBeIdempotent committedThen500 := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  obtain ⟨hp, _⟩ := h
  cases hp

/-- Finding: without the parenthetical that exempts 415 (and 429), "do not
retry 4xx" contradicts "gzip/zstd 415 MUST be retried". -/
theorem blanket_4xx_ban_contradicts_gzip_415_retry :
    let a : Attempt := { encoding := .gzip, status := .unsupported }
    mustRetryGzip415 a ∧ is4xx a.status = true ∧
      ¬ ∃ retry : Attempt → Prop, blanket4xxBan retry ∧ retry a := by
  refine ⟨?_, rfl, ?_⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · intro ⟨retry, hban, hret⟩
    exact hban _ rfl hret

/-- Finding: "sorted by timestamp (older first)" is true of both `≤` and `<`,
and those readings disagree on a duplicate timestamp. The duplicate payload is
legal under the weak reading and illegal under the strict one. -/
theorem timestamp_order_readings_disagree :
    nondecreasing [0, 0] = true ∧ strictlyIncreasing [0, 0] = false ∧
      requestWF .none .weak Examples.duplicateTimestamps = true ∧
      requestWF .none .strict Examples.duplicateTimestamps = false := by
  native_decide

/-- Finding: the untyped-help annotation appends every time it is applied, so
a forwarder that runs the rule again changes help text that was already marked. -/
theorem inferred_help_not_idempotent :
    markInferredHelp (markInferredHelp "") ≠ markInferredHelp "" ∧
      markInferredHelp "" = "(type inferred from untyped)" := by
  native_decide

/-- Finding: empty label names are forbidden on series labels and not mentioned
for exemplar labels. The same ref encoding accepts an empty exemplar name. -/
theorem empty_exemplar_label_accepted_series_label_rejected :
    requestWF .none .weak Examples.emptyExemplarLabel = true ∧
      requestWF .stateless .weak Examples.emptyExemplarLabel = true ∧
      requestWF .none .weak Examples.emptySeriesLabel = false := by
  native_decide

/-- Finding: nothing requires `start_timestamp ≤ timestamp` when the start
timestamp is set. A start five seconds after the sample is a valid gauge. -/
theorem start_after_sample_time_accepted :
    requestWF .none .strict Examples.startAfterSample = true ∧
      requestWF .statelessSt .strict Examples.startAfterSample = true := by
  native_decide

/-- Finding: senders MUST emit a stale marker when a histogram series is
discontinued, the only legal place for `0x7ff0000000000002` is `Sample.value`,
and a histogram has no such field. Putting the bits in `sum` (the usual
implementation choice) is one of the locations this reading forbids. -/
theorem stale_histogram_must_has_no_legal_carrier :
    histogramDiscontinuationRequiresMarker = true ∧
      bitsAllowed .sampleValue = true ∧
      bitsAllowed .histogramSum = false ∧
      bitsAllowed .histogramCount = false ∧
      bitsAllowed .histogramZeroCount = false ∧
      bitsAllowed .histogramZeroThreshold = false := by
  native_decide

end Prw
