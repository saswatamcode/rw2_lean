import Prw.Basic
import Prw.Histogram
import Prw.Request
import Prw.Http
import Prw.Examples

/-
Properties that do hold: mode strength, wire compatibility, content
negotiation, and the executable checks on the closed requests in `Examples`.
-/

namespace Prw

theorem int64_bounds :
    isInt64 (-9223372036854775808) = true ∧
      isInt64 9223372036854775807 = true ∧
      isInt64 (-9223372036854775809) = false ∧
      isInt64 9223372036854775808 = false := by
  native_decide

theorem dunder_name_matches_legacy_label_regex :
    isLegacyLabelName "__name__" = true ∧ isLegacyLabelName "" = false ∧
      isLegacyMetricName "" = false ∧ isLegacyMetricName "up" = true := by
  native_decide

theorem untyped_inference_cases :
    inferUntypedType "requests_total" = .counter ∧
      inferUntypedType "requests" = .gauge ∧
      inferUntypedType "classic_bucket" = .gauge := by
  native_decide

theorem zero_timestamp_overloaded :
    readSampleTimestamp 0 = .unixEpochMs ∧
      readStartTimestamp 0 = .unset ∧
      readSampleTimestamp 0 ≠ readStartTimestamp 0 := by
  decide

theorem v1_is_snappy_only :
    encodingAllowed .v1 .snappy = true ∧
      encodingAllowed .v1 .gzip = false ∧
      encodingAllowed .v1 .zstd = false := by
  decide

theorem snappy_universally_supported :
    encodingAllowed .v1 .snappy = true ∧ encodingAllowed .v2 .snappy = true ∧
      encodingAllowed .v2 .gzip = true ∧ encodingAllowed .v2 .zstd = true := by
  decide

theorem bare_content_type_is_not_v2 :
    contentTypeAllowed .v2 .bare = false ∧
      contentTypeAllowed .v1 .bare = true ∧
      contentTypeAllowed .v2 (.v2 (some .stateless)) = true ∧
      contentTypeAllowed .v2 (.v2 none) = true ∧
      contentTypeAllowed .v2 (.v2 (some .none)) = true ∧
      contentTypeAllowed .v2 (.v2 (some .statelessSt)) = true := by
  decide

theorem user_cannot_set_reserved_headers :
    userHeadersAllowed ["X-Scope-OrgID"] = true ∧
      userHeadersAllowed ["Content-Type"] = false ∧
      userHeadersAllowed ["User-Agent"] = false := by
  decide

theorem gzip_415_retries_to_supported_encoding :
    mustRetryGzip415 { encoding := .gzip, status := .unsupported } ∧
      encodingAllowed .v2 .snappy = true := by
  constructor
  · exact ⟨rfl, Or.inl rfl⟩
  · rfl

theorem carveout_permits_the_mandated_gzip_retry :
    carveoutRetry { encoding := .gzip, status := .unsupported } ∧
      is4xx .unsupported = true ∧
      ¬ bannedDespiteCarveout { encoding := .gzip, status := .unsupported } := by
  refine ⟨?_, rfl, ?_⟩
  · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  · intro h
    obtain ⟨_, _, hnot, _⟩ := h
    exact hnot rfl

/-- Cross-decoding drops every populated top-level field in both directions,
because v2 reserves 1–3 and stores its data in 4 and 5. -/
theorem v2_payload_decoded_as_v1_is_empty :
    retained v1WriteRequestFields v2RequestFields = [] := by
  rfl

theorem v1_payload_decoded_as_v2_is_empty :
    retained v2RequestFields v1WriteRequestFields = [] := by
  rfl

/-- The empty-message trick is only a top-level field-number fact. Nested
`TimeSeries` messages reuse field numbers, so a future top-level collision
would not stay empty. -/
theorem nested_timeseries_fields_collide :
    retained v1TimeSeriesFields v2TimeSeriesFields ≠ [] := by
  decide

theorem bare_histogram_ok : histogramWF (Histogram.bare 1000 0) = true := by
  native_decide

theorem custom_histogram_ok : histogramWF Examples.customHist = true := by
  native_decide

theorem both_bucket_encodings_rejected : histogramWF Examples.bothBuckets = false := by
  native_decide

theorem negative_absolute_bucket_rejected : histogramWF Examples.negDeltaHist = false := by
  native_decide

theorem schema_9_rejected : histogramWF Examples.badSchemaHist = false := by
  native_decide

theorem decreasing_custom_bounds_rejected : histogramWF Examples.badCustomHist = false := by
  native_decide

theorem gauge_valid_in_every_mode :
    requestWF .none .weak Examples.gaugeRequest = true ∧
      requestWF .none .strict Examples.gaugeRequest = true ∧
      requestWF .stateless .weak Examples.gaugeRequest = true ∧
      requestWF .statelessSt .weak Examples.gaugeRequest = true := by
  native_decide

theorem empty_batch_ok :
    requestWF .none .weak Examples.emptyBatch = true := by
  native_decide

theorem symbols_must_start_with_empty :
    requestWF .none .weak Examples.noEmptyHead = false := by
  native_decide

theorem duplicate_symbols_rejected :
    requestWF .none .weak Examples.dupSymbols = false := by
  native_decide

theorem metadata_only_rejected :
    requestWF .none .weak Examples.metadataOnly = false := by
  native_decide

theorem odd_label_refs_rejected :
    requestWF .none .weak Examples.oddRefs = false := by
  native_decide

theorem out_of_range_ref_rejected :
    requestWF .none .weak Examples.outOfRangeRef = false := by
  native_decide

theorem unsorted_labels_rejected :
    requestWF .none .weak Examples.unsortedLabels = false := by
  native_decide

theorem duplicate_label_names_rejected :
    requestWF .none .weak Examples.duplicateLabelNames = false := by
  native_decide

theorem empty_series_label_rejected :
    requestWF .none .weak Examples.emptySeriesLabel = false := by
  native_decide

theorem out_of_order_timestamps_rejected :
    requestWF .none .weak Examples.outOfOrder = false ∧
      requestWF .none .strict Examples.outOfOrder = false := by
  native_decide

theorem histogram_only_valid :
    requestWF .none .weak (Examples.histogramOnly 0) = true ∧
      requestWF .stateless .weak (Examples.histogramOnly 0) = true ∧
      requestWF .statelessSt .weak (Examples.histogramOnly 500) = true := by
  native_decide

theorem custom_request_valid_in_stateless_st :
    requestWF .statelessSt .strict Examples.customRequest = true := by
  native_decide

theorem exemplar_only_legal_in_none_only :
    requestWF .none .weak Examples.exemplarOnly = true ∧
      requestWF .stateless .weak Examples.exemplarOnly = false ∧
      requestWF .statelessSt .weak Examples.exemplarOnly = false := by
  native_decide

theorem unspecified_type_rejected_in_stateless :
    requestWF .none .weak Examples.unspecifiedType = true ∧
      requestWF .stateless .weak Examples.unspecifiedType = false := by
  native_decide

theorem histogram_typed_float_samples_rejected_in_stateless :
    requestWF .none .weak Examples.histogramTypedFloat = true ∧
      requestWF .stateless .weak Examples.histogramTypedFloat = false := by
  native_decide

theorem classic_le_bucket_rejected_in_stateless :
    requestWF .none .weak Examples.classicBucket = true ∧
      requestWF .stateless .weak Examples.classicBucket = false ∧
      requestWF .statelessSt .weak Examples.classicBucket = false := by
  native_decide

theorem counter_start_required_only_in_stateless_st :
    requestWF .stateless .weak (Examples.counterRequest 0) = true ∧
      requestWF .statelessSt .weak (Examples.counterRequest 0) = false ∧
      requestWF .statelessSt .weak (Examples.counterRequest 500) = true := by
  native_decide

theorem stale_marker_exempt_from_start_timestamp :
    requestWF .statelessSt .weak Examples.staleCounter = true := by
  native_decide

theorem gauge_without_start_ok_in_stateless_st :
    requestWF .statelessSt .weak Examples.gaugeRequest = true := by
  native_decide

theorem summary_sum_and_count_require_start_quantile_does_not :
    requestWF .statelessSt .weak Examples.summarySum = false ∧
      requestWF .statelessSt .weak Examples.summaryCount = false ∧
      requestWF .statelessSt .weak Examples.summaryQuantile = true ∧
      requestWF .stateless .weak Examples.summarySum = true := by
  native_decide

theorem mixed_on_one_series_invalid :
    requestWF .none .weak Examples.mixedOne = false ∧
      requestWF .stateless .weak Examples.mixedOne = false := by
  native_decide

theorem mixed_split_valid_in_strictest_mode :
    requestWF .statelessSt .weak Examples.mixedTwo = true ∧
      requestWF .stateless .weak Examples.mixedTwo = true ∧
      requestWF .none .strict Examples.mixedTwo = true := by
  native_decide

theorem gauge_sends_one_sample :
    countSamples Examples.gaugeRequest = 1 ∧
      countHistograms Examples.gaugeRequest = 0 ∧
      countExemplars Examples.gaugeRequest = 0 := by
  native_decide

theorem mode_chain_on_stateless_st_gauge :
    requestWF .statelessSt .weak Examples.gaugeRequest = true →
      requestWF .stateless .weak Examples.gaugeRequest = true ∧
        requestWF .none .weak Examples.gaugeRequest = true := by
  intro h
  exact ⟨statelessSt_implies_stateless h, stateless_implies_none (statelessSt_implies_stateless h)⟩

end Prw
