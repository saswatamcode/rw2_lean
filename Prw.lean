import Prw.Basic
import Prw.Histogram
import Prw.Request
import Prw.Http
import Prw.Examples
import Prw.Theorems
import Prw.Inconsistencies

/-
Prometheus Remote-Write 2.0, spec 2.0-rc.7 (October 2026), as a Lean 4 model.

Source text: https://prometheus.io/docs/specs/prw/remote_write_spec_2_0/
Schema source of truth named by that text:
`prompb/io/prometheus/write/v2/types.proto`.

`lake build` typechecks the model. There are no `sorry`s.

The contradictions and coverage gaps are the theorems in `Prw/Inconsistencies.lean`:

* `written_header_rules_are_inconsistent`
* `sync_success_and_missing_header_disagree`
* `reclassify_as_415_agrees_with_zero_not_with_success`
* `metric_name_recommendation_conflicts_with_reserved_prefix`
* `distinct_comment_rejects_every_valid_mixed_request`
* `semver_claim_contradicts_mode_permission`
* `retry_without_idempotency`
* `blanket_4xx_ban_contradicts_gzip_415_retry`
* `timestamp_order_readings_disagree`
* `inferred_help_not_idempotent`
* `empty_exemplar_label_accepted_series_label_rejected`
* `start_after_sample_time_accepted`
* `stale_histogram_must_has_no_legal_carrier`

Positive results (mode monotonicity, the v1/v2 field-number trick, negotiation,
and the closed requests) are in `Prw/Theorems.lean`.
-/
