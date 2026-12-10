# Prometheus Remote-Write 2.0 in Lean

This repository is a Lean 4 model of the [Prometheus Remote-Write 2.0 specification, release candidate 2.0-rc.7](https://prometheus.io/docs/specs/prw/remote_write_spec_2_0/) (October 2026), together with the protobuf schema that text names as the source of truth for the message: `prompb/io/prometheus/write/v2/types.proto` in the Prometheus repository.

The model turns the spec's rules into definitions a proof assistant can check. `lake build` typechecks the whole development. There are no `sorry`s. Contradictions are theorems of the form "these two readings cannot both be true." Coverage gaps are theorems that show an obligation and the place the text leaves it unmet. Closed example requests show which payloads the validator accepts.

The development is a logical model of the normative text. Wire encodings appear as the constraints the spec states about them: integer widths, field numbers, symbol indexes, and the stale-marker bit pattern.

## Build

The toolchain is pinned in `lean-toolchain` to Lean `4.36.0`. With [elan](https://github.com/leanprover/elan) installed:

```sh
lake build
```

`lakefile.toml` builds the single library `Prw`. `lake-manifest.json` records that the library has no package dependencies; everything used is in the Lean standard library. Lean imports are not transitive, so each file imports the modules whose names it mentions.

## How a spec sentence becomes a definition

The spec uses RFC 2119 words. This development keeps them apart so a conflict between recommendations is provable, and so a recommendation is not smuggled into the validity checker.

| Spec word | Encoding |
|---|---|
| MUST, MUST NOT, SHALL, REQUIRED | A `Bool` predicate that is part of `requestWF`, `histogramWF`, or an HTTP obligation. `true` means the rule holds. |
| SHOULD, SHOULD NOT, RECOMMENDED | A separate predicate, not folded into `requestWF`. Two SHOULDs can be proved jointly unsatisfiable. |
| MAY, OPTIONAL | An explicit disjunction of permitted policies, as in `permitted` for receiver modes. |
| Comments that use "MUST" or "distinct" | Treated as part of the spec, because the document says the proto file is the schema source of truth and because those comments are copied into the spec page. |

Two layers sit on top of that:

- **Executable predicates** return `Bool`. A closed request can be accepted or rejected by computation. Theorems about particular payloads use `native_decide` when the check walks strings, because the kernel reducer does not unfold `String.startsWith`.
- **Logical predicates** return `Prop`. These are the statements that quantify over every request, every status code, or every label set. The contradiction proofs are `Prop` proofs checked by the kernel.

`requestWF mode order request` is the main executable judgment. `mode` is `none`, `stateless`, or `statelessSt`. `order` is a parameter because the sentence "samples are sorted by timestamp, older first" is true of both non-decreasing order and strictly increasing order, and those disagree on a repeated timestamp. The model refuses to pick one silently. See `OrderReading` in `Prw/Request.lean` and `timestamp_order_readings_disagree`.

## What the model covers

In scope:

- The `io.prometheus.write.v2.Request` message: the symbol table, series, float samples, exemplars, metadata, and native histograms, including the constraints written on the proto (`schema`, spans versus deltas, custom buckets).
- The three content-type modes and the extra MUSTs each mode adds.
- The HTTP rules the spec states about `Content-Type`, `Content-Encoding`, reserved headers, partial writes, retries, and the `X-Prometheus-Remote-Write-*-Written` headers.
- The top-level field numbers that make a v1 `prometheus.WriteRequest` and a v2 `Request` decode as empty messages under each other's schema.

Left in the documents they come from:

- The full native-histogram specification beyond the constraints written on the v2 proto. In particular, this model does not require that bucket counts sum to `count`.
- Byte-for-byte protobuf or compression. Field numbers are a list of integers. Snappy, gzip, and zstd appear as which encodings a payload version may use.
- Receiver-specific limits (label count, label length, "we do not store native histograms"). The spec says those are out of scope.
- The 1.0 `prometheus.WriteRequest` sample layout, except the field numbers needed for the cross-decode claim.

## Module map

```text
Prw.lean                  root import and index of findings
Prw/Basic.lean            shared types, symbol table, string rules
    └── Prw/Histogram.lean    Histogram message and its internal rules
            └── Prw/Request.lean   Request, TimeSeries, modes, requestWF
Prw/Http.lean             status codes, content negotiation, retries, headers
Prw/Examples.lean         closed requests used as witnesses
Prw/Theorems.lean         rules that hold, checked on those witnesses
Prw/Inconsistencies.lean  contradictions and coverage gaps
```

`Prw/Http.lean` depends only on `Prw/Basic.lean`. `Prw/Examples.lean` builds requests out of `Request` and `Histogram`. `Prw/Theorems.lean` and `Prw/Inconsistencies.lean` import the pieces they prove things about. `Prw.lean` imports every module so `lake build` checks the whole library.

## `Prw.lean`

The library root. It has no definitions of its own. Importing it pulls in every module, and its module comment lists the finding theorems. This is the file `lakefile.toml` builds.

## `Prw/Basic.lean`

Shared vocabulary used by every other module. It represents the parts of the spec that are not tied to one protobuf message: numeric wire ranges, metric types, the three modes, the legacy name grammars, the symbol table, and the small list lemmas the later proofs need.

### Wire numbers and the stale marker

`FloatBits` is a `UInt64`. Equality is equality of bits, so the stale-marker NaN `0x7ff0000000000002` (`staleNaN`, `isStaleBits`) is a different value from every other NaN. That matches the spec sentence that names this exact bit pattern and says it must not be used for anything else.

`isInt64`, `isInt32`, `isUInt32`, and `isUInt64` are the protobuf integer ranges. Timestamps are mathematical `Int`s that must lie in int64. Symbol indexes and span lengths must fit in uint32. Histogram observation counts that are integers must fit in uint64. Lean's `Int` and `Nat` are unbounded, so these predicates put the wire limits back.

### Metric type and mode

`MetricType` is the proto enum: `unspecified`, `counter`, `gauge`, `histogram`, `gaugeHistogram`, `summary`, `info`, `stateset`. The zero value is `unspecified`, matching `METRIC_TYPE_UNSPECIFIED = 0`.

`Mode` is the `;mode=` parameter:

| Constructor | Spec |
|---|---|
| `none` | Omitted `;mode=`, or explicit `;mode=none`. Structural rules that are SHOULD stay optional. |
| `stateless` | Exemplars must sit on a series that has samples or histograms. `Metadata.type` must be set. Classic `le` buckets and histogram-typed float series are rejected. |
| `statelessSt` | Everything in `stateless`, plus start timestamps on cumulative series. |

### Names, help text, and order

`isLegacyMetricName` and `isLegacyLabelName` are the two regular expressions the spec gives as SHOULDs: `[a-zA-Z_:]([a-zA-Z0-9_:])*` for metric names and `[a-zA-Z_]([a-zA-Z0-9_])*` for label names. They are character checks, not part of `requestWF`. The spec says names outside these patterns are still legal UTF-8. `hasDunderPrefix` recognizes the reserved `__` prefix used by the SHOULD NOT rule.

`markInferredHelp` is the `stateless` help-text rewrite: an empty help string becomes `(type inferred from untyped)`, and a non-empty one gains that sentence appended. `inferUntypedType` is the fallback the same paragraph describes: a name ending in `_total` is a counter, every other unknown name is a gauge.

`nondecreasing` and `strictlyIncreasing` are the two readings of timestamp order.

### Symbol table

`symbolsWF` is the symbol-table MUST: the array is non-empty, index 0 is `""`, and the strings are deduplicated. `refInRange` requires an index to fit in uint32 and to be a real position in that array. `nodupStrings` is the dedup check.

`empty_string_only_at_zero` is the theorem that makes interning unambiguous. If the table is well-formed, the empty string occurs at index 0 and at no other index. Help and unit refs that mean "unset" therefore have one legal encoding. The proof goes through `nodupStrings_nodup`, which turns the `Bool` dedup check into Lean's `List.Nodup`, and `nodup_get_unique`, which says a duplicate-free list has unique indexes for equal elements.

The other lemmas in this file (`bool_and_elim`, `bool_and_intro`, `bool_or_elim`, `isEmpty_eq_true_iff`, `pairwise_on_mem`, `head_is_get`) are bookkeeping used when a later proof peels a `Bool` conjunction or moves a `List.Pairwise` fact from indexes to elements.

## `Prw/Histogram.lean`

The `Histogram` protobuf message and the constraints written in its comments. The remote-write spec points at the native-histogram document for the full layout and then inlines the message. This file formalizes the comments that ship with the message: which schemas are valid, how spans describe buckets, that a histogram uses either integer deltas or float absolute counts, and how custom buckets (`schema = -53`) are laid out.

### The message

`ResetHint` is `unspecified`, `yes`, `no`, or `gauge`. `histogramWF` does not read it. `reset_hint_irrelevant` proves that changing only the hint leaves well-formedness unchanged, which is the spec's silence on the hint recorded as a theorem.

`Count` is the `oneof` used for both the observation count and the zero-bucket count: an integer `Nat` or a float bit pattern. `countWireOK` requires an integer count to fit in uint64. `countIsInt` and `countIsFloat` tell the side checker which bucket array is legal.

`BucketSpan` is `offset : Int` (sint32) and `length : Nat` (uint32). `spanWF` checks those widths.

`Histogram` itself carries count, sum, schema, zero threshold, zero count, negative and positive spans, deltas, and absolute counts, the reset hint, timestamp, custom bounds, and start timestamp. `sum`, `zeroThreshold`, and float counts are `FloatBits`. Custom bounds are a `List Int`. The spec requires those bounds to be monotonically increasing; an `Int` carrier makes that a mathematical statement. Sample values stay bit patterns in `Prw/Request.lean`, because the stale marker is a specific bit pattern and custom bounds are not.

### Spans

`emitFrom` walks spans the way Prometheus does. The running index starts at 0. Each span adds its `offset` to the index, then emits `length` consecutive bucket indexes, and the next span continues from the end of that run. `spanLength` is the total number of buckets the spans claim. `emitFrom_length` proves the walk emits exactly that many indexes, for any starting index. `emit_first_span_example` checks the smallest case: offset 0 and length 2 emits `[0, 1]`.

### One side of a histogram

`sideWF` is one of the negative side or the positive side:

- Spans have legal integer widths.
- Deltas and absolute counts are not both present.
- If neither array is present, the spans cover no buckets.
- If deltas are present, their length equals the span coverage, each delta fits in int64, the count is not a float count, and rebuilding absolute counts from the deltas stays non-negative. The first delta is relative to zero, matching the proto comment.
- If absolute float counts are present, their length equals the span coverage and the count is not an integer count.

`deltasNonneg` is that rebuild. `negative_leading_delta_rejected` shows a first delta of `-1` fails. `delta_may_touch_zero` shows `[1, -1]` succeeds, because the absolute counts are `1` then `0`.

### Schema and custom buckets

`schemaOK` accepts `-53` and every integer from `-4` through `8`. `schema_bounds` checks the endpoints and the first integers outside them (`-5`, `9`, `-54`). `histogramWF` also requires the schema to fit in sint32.

For schema `-53`, `customLayoutOK` requires:

- no negative spans, deltas, or counts
- a zero count that is absent or the integer 0 (`zeroUnused`)
- strictly increasing custom bounds (`strictlyIncreasingInts`)
- every positive bucket index in `0 .. customValues.length` inclusive (`indicesInCustom`), where the last index is the implicit `+Inf` bucket

For every other legal schema, `customValues` must be empty. The proto describes that field as the extra data for non-exponential layouts.

`histogramWF` is the conjunction of schema, integer widths, both sides, and the custom-bucket branch. `Histogram.bare` is an empty integer histogram at schema 0, used as a known-good starting point in the examples.

## `Prw/Request.lean`

The `io.prometheus.write.v2.Request` message, the per-series rules, the three modes, and the proofs that the modes are nested and that a valid mixed series cannot have unique label sets.

### Records

These mirror the proto, with references kept as `Nat` indexes into the request's symbol table until `resolvePairs` turns them into strings.

| Lean type | Proto | Fields that matter to the rules |
|---|---|---|
| `Label` | a resolved name/value pair | `name`, `value` |
| `Sample` | `Sample` | `value : FloatBits`, `timestamp`, `startTimestamp` |
| `Exemplar` | `Exemplar` | `labelRefs`, `value`, `timestamp` |
| `Metadata` | `Metadata` | `type`, `helpRef`, `unitRef` |
| `TimeSeries` | `TimeSeries` | `labelRefs`, `samples`, `histograms`, `exemplars`, `metadata` |
| `Request` | `Request` | `symbols`, `timeseries` |

`Sample.ofTs` and `Exemplar.make` are constructors for the examples. A sample's default start timestamp is `0`, which the spec defines as "unset."

`OrderReading` is `weak` (`≤`, non-decreasing) or `strict` (`<`). `timestampsOK` selects the check. Both are applied to sample timestamps and to histogram timestamps. Exemplar timestamps have no order requirement in the spec, so `exemplarWF` does not sort them.

### Resolving symbols

`resolvePairs` reads `labels_refs` as consecutive name/value indexes. It returns `none` when the list has odd length or any index fails `refInRange`. It returns the labels, including empty strings, when every index is legal. Empty strings are rejected later, and only for series labels. That split is deliberate: the emptiness MUST is written under "Series Labels," and the exemplar section does not repeat it. `empty_exemplar_label_accepted_series_label_rejected` in `Prw/Inconsistencies.lean` is the witness.

`pairsStrictlySorted` requires each label name to be strictly less than the next. Together with "no repeated label names," strict increase is the lexicographic order the spec asks for. Comparison is Lean's `String` order, which is Unicode code-point order and therefore UTF-8 byte order. `pairsNonempty` rejects an empty name or an empty value. `hasLeLabel` detects the `le` label used by classic histogram buckets. `metricName` reads the value of `__name__`, or `""` when that label is absent. The spec says a series SHOULD carry `__name__`; `requestWF` does not require it.

### One series

`baseSeries` is what every mode requires, after the refs resolve:

- `payloadExclusive`: the series does not contain both float samples and histograms.
- labels are strictly sorted and have non-empty names and values
- every sample and histogram has int64 timestamps, and the chosen timestamp order holds
- every histogram passes `histogramWF`
- every exemplar has an int64 timestamp and resolvable, strictly sorted labels
- `helpRef` and `unitRef` are in range (`metaRefsInRange`)
- `hasPayload`: there is at least one sample, histogram, or exemplar

`statelessAdds` is the `stateless` paragraph:

- at least one sample or histogram, so an exemplar-only series fails
- `Metadata.type` is not `unspecified`
- a series with float samples and an `le` label fails (classic buckets)
- a series typed `histogram` or `gaugeHistogram` that still carries float samples fails

`startAdds` is the `stateless-st` paragraph. `needsSampleStart` is true for counters, for histograms, and for summaries whose metric name ends in `_sum` or `_count` (`summarySumOrCount`). `sampleStartOK` then requires a non-zero start timestamp on those samples, with one exemption: a sample whose value is `staleNaN`. `histogramStartOK` requires a non-zero start timestamp on histogram messages of type counter or histogram. No histogram is treated as a stale marker, because the spec names the stale bit pattern as a sample value. That choice is the subject of `stale_histogram_must_has_no_legal_carrier`.

`modeAdds` stacks these. `none` adds nothing. `stateless` adds `statelessAdds`. `statelessSt` adds `statelessAdds` and `startAdds`.

`timeSeriesWF` resolves the series refs and requires `baseSeries` and `modeAdds`. `optionSat` is the small wrapper that turns "resolve failed" into `false` while still being a `Bool` conjunction the proofs can take apart. `requestWF` requires `symbolsWF` and `timeSeriesWF` on every series.

### Counting and uniqueness

`countSamples`, `countHistograms`, and `countExemplars` sum the corresponding lists across the request. The synchronous-2xx finding uses them: a successful sync write of `Examples.gaugeRequest` wrote one sample, so a missing Samples-Written header (read as 0) disagrees with that success.

`seriesLabelsUnique` / `labelSetsUnique` say no two series carry the same `labelRefs` list. `MixesFloatAndHistogram` is the logical statement "some series in this request has float samples, and some series with the same label refs has histograms." The two series may be the same element. `mixesFloatAndHistogram` is the executable version of that statement. `mixes_spec` proves the `Bool` check implies the `Prop`.

### Theorems proved in this file

`payloadExclusive_iff` and `timeSeriesWF_exclusive` turn the exclusivity bit into "the sample list is empty or the histogram list is empty." `requestWF_mem` says every series of a valid request is itself valid.

`modeAdds_st_imp_stateless`, `modeAdds_stateless_imp_none`, `timeSeriesWF_of_modeAdds`, and `requestWF_mono` are the nesting lemmas. From them:

- `statelessSt_implies_stateless`
- `stateless_implies_none`

So a request accepted in a stricter mode is accepted in every weaker mode. The extra checks are conjuncts, which is why the implication holds for every request, not only the examples.

`seriesLabelsUnique_pairwise` turns the executable uniqueness check into `List.Pairwise` of "label refs differ." `split_must_contradicts_distinct_comment` uses that, plus exclusivity, to prove the schema clash: if a request is valid and it mixes float samples with histograms under one label set, then its label sets are not unique. A valid series cannot hold both payloads, so the mix uses two series, and those two series share labels. The proof is parameterized by mode and by timestamp reading. `Prw/Inconsistencies.lean` packages it with a concrete witness.

## `Prw/Http.lean`

The on-the-wire behavior around the protobuf body: which status codes exist in the argument, which encodings and content types go together, what a sender is required to do on retry, and how the Written headers are read. The status type contains only the codes the spec discusses. In this file, "2xx", "4xx", and "5xx" mean those named codes.

### Status

| Constructor | Code the spec talks about |
|---|---|
| `ok` | 200 |
| `accepted` | 202 |
| `noContent` | 204 |
| `badRequest` | 400 |
| `unsupported` | 415 |
| `tooManyRequests` | 429 |
| `serverError` | 500, standing in for the 5xx class |

`is2xx`, `is4xx`, and `is5xx` classify them. `isSync2xx` is a 2xx other than 202: the receiver finished the write in the request. `accepted_is_2xx` is the one-line fact the Written-header contradiction needs. `accepted_is_not_sync` and `ok_is_sync` pin the sync boundary.

`partialStatusOK` allows 400, 429, and 500 for a partial write. `partial_never_2xx` proves every such status is outside 2xx, by cases on the status enum. `senderMustRetryStatus` is true only for 5xx. `success_is_not_retried` proves no 2xx, including 202, is in that MUST.

### Content negotiation

`Encoding` is `snappy`, `gzip`, or `zstd`. `Payload` is `v1` (`prometheus.WriteRequest`) or `v2`. `encodingAllowed` accepts only snappy for v1, and all three encodings for v2.

`ContentType` is `bare` (`application/x-protobuf` with no `proto` parameter), `v1` (the parameter names `prometheus.WriteRequest`), or `v2` with an optional mode. `contentTypeAllowed` accepts `bare` and `v1` for a v1 body, and any `v2` mode parameter for a v2 body. A v2 body with the bare header is rejected. That is the list under "Senders MUST send one of the following supported header values."

`isReservedHeader` names `Content-Encoding`, `Content-Type`, `X-Prometheus-Remote-Write-Version`, and `User-Agent`. `userHeadersAllowed` rejects a caller-supplied list that contains any of them.

### Written headers and retries

`WrittenInterp` is a function from status to `Option Nat`. `some 0` means "a missing header is read as zero written." `none` means "do not assume a count."

`literalMissingMeansZero` is the sentence "on a 2xx or a 4xx, missing means 0," applied to every such status, 202 included. `mustNotAssumeZeroOn202` is the later MUST NOT. `repairedInterp` is the same rule with 202 removed: 204 and 400 still map to 0, and 202 maps to "do not assume." The inconsistency file proves the literal pair is impossible and that the repair satisfies the MUST NOT while failing the literal universal claim.

`writtenOnSyncSuccess` returns the number of elements sent. `writtenOnMissingHeader` is 0. `writtenOn415` is 0. Those three numbers are what the 200-versus-missing-header argument compares.

`Observation` is what the sender sees: status, whether any Written header was present, and whether the request was v2. `successRetry` says a sync 2xx is not retried. `brokenRetry` says a v2 request that received a sync 2xx and no Written headers is treated as 415, which is the "detect a broken 1.0 receiver" paragraph. `suspectV1Receiver` is the concrete case: HTTP 200, no Written headers, v2 body.

`Attempt` pairs an encoding with a status. `mustRetryGzip415` is the MUST that a gzip or zstd body rejected with 415 is retried. `blanket4xxBan` is that sentence's surrounding "do not retry 4xx" with the "except 429 and 415" parenthetical deleted. `carveoutRetry` puts the parenthetical back: retry 5xx, and allow a retry of 429 and of a gzip/zstd 415. `bannedDespiteCarveout` is a 4xx retry that the carve-out still forbids. The theorems show the parenthetical is what keeps the two sentences compatible.

`ServerReply` records a status, whether the receiver had already committed data, and whether this response is the spec's "please retry this partial write" case. `senderMustRetry` is "5xx implies retry." `receiverMustBeIdempotent` is "idempotency is required when the receiver asked for a partial retry." `committedThen500` is a 500 after a commit, with `partialRetry` false. That is the witness that the retry obligation is wider than the idempotency obligation.

### Field numbers and receiver policy

`v1WriteRequestFields` is `[1, 3]`: v1 timeseries and metadata. Field 2 is reserved and carries nothing. `v2RequestFields` is `[4, 5]`: symbols and timeseries. Fields 1–3 are reserved on the v2 request. `v1TimeSeriesFields` and `v2TimeSeriesFields` are the nested series messages, which both use fields starting at 1. `retained` keeps the field numbers that appear in both lists. The empty cross-decode result is `retained` of the two top-level lists. The nested lists are there to show the trick depends on the top-level reservation.

`ReceiverPolicy` is a function from `Mode` to whether the receiver accepts that mode. `readsEverySender` says it accepts all three. `permitted` is the disjunction the modes section allows: accept everything, accept `stateless` and `stateless-st`, or accept only `stateless-st`. `stOnly` is that third policy.

### Stale-marker locations and timestamp zero

`StaleLocation` lists the sample value and the histogram float fields that could physically hold `0x7ff0000000000002`: sum, count, zero count, and zero threshold. `bitsAllowed` is true only for `sampleValue`. `histogramDiscontinuationRequiresMarker` records the MUST that a discontinued series, including a histogram series, sends a stale marker. The inconsistency file puts those next to each other.

`TimestampMeaning` is `unixEpochMs` or `unset`. `readSampleTimestamp` maps every integer, including 0, to the epoch. `readStartTimestamp` maps 0 to unset and every other integer to the epoch. `zero_timestamp_overloaded` in `Prw/Theorems.lean` proves those readings of 0 differ.

## `Prw/Examples.lean`

Closed values. Nothing here is a proof. `Prw/Theorems.lean` and `Prw/Inconsistencies.lean` quantify the validators over these constants, so a change to the validator that accepts a bad payload or rejects a good one fails the build.

Every ordinary request shares one symbol table, `symbols`. It starts with `""`, it is duplicate-free, and label names sort in code-point order. The indexes are:

| Index | String | Role in the witnesses |
|---|---|---|
| 0 | `""` | the mandatory empty symbol; also the empty exemplar label |
| 1 | `__name__` | metric-name label |
| 2 | `up` | gauge metric name |
| 3 | `job` | label name |
| 4 | `api` | label value |
| 5 | `process start` | help text |
| 6 | `seconds` | unit |
| 7 | `trace_id` | exemplar label name |
| 8 | `abc` | exemplar label value |
| 9 | `requests_total` | counter metric name |
| 10 | `rpc_duration_sum` | summary `_sum` |
| 11 | `rpc_duration_count` | summary `_count` |
| 12 | `rpc_duration` | summary quantile series |
| 13 | `quantile` | summary label |
| 14 | `0.99` | quantile value |
| 15 | `classic_bucket` | classic histogram bucket metric |
| 16 | `le` | classic bucket label |
| 17 | `+Inf` | classic bucket boundary |

`series` and `req` build a `TimeSeries` and a `Request` against that table. Help and unit default to indexes 5 and 6. The metric type defaults to `gauge`.

The requests, and the situation each one isolates:

| Name | What it is |
|---|---|
| `gaugeRequest` | `__name__="up"`, `job="api"`, one float sample, no start timestamp. |
| `counterRequest` | `requests_total`, with a chosen start timestamp and value. |
| `staleCounter` | that counter with value `staleNaN` and start timestamp 0. |
| `histogramOnly` | the same `up` labels, one bare histogram, chosen start timestamp. |
| `customHist`, `customRequest` | schema `-53`, bounds `[0, 10, 20]`, three positive buckets. |
| `bothBuckets` | deltas and absolute counts both populated. |
| `negDeltaHist` | a positive delta of `-1`. |
| `badSchemaHist` | schema 9. |
| `badCustomHist` | custom bounds `[10, 0]`. |
| `mixedTwo` | two series, same labels: a gauge sample, and a histogram with a start timestamp. |
| `mixedOne` | one series carrying both a sample and a histogram. |
| `exemplarOnly` | labels plus one `trace_id` exemplar, no samples or histograms. |
| `emptyExemplarLabel` | a valid gauge whose exemplar name and value are both the empty symbol. |
| `emptySeriesLabel` | a series label whose name is the empty symbol. |
| `metadataOnly` | labels and metadata, no samples, histograms, or exemplars. |
| `unspecifiedType` | a gauge-shaped series with `METRIC_TYPE_UNSPECIFIED`. |
| `histogramTypedFloat` | float samples on a series typed `histogram`. |
| `classicBucket` | `__name__`, `job`, and `le`, in sorted order, as float samples. |
| `summarySum`, `summaryCount`, `summaryQuantile` | the three summary series, no start timestamp. |
| `duplicateTimestamps` | two samples at timestamp 1000. |
| `outOfOrder` | timestamp 2000 then 1000. |
| `startAfterSample` | sample timestamp 1000, start timestamp 5000. |
| `unsortedLabels` | `job` before `__name__`. |
| `duplicateLabelNames` | `__name__` twice. |
| `oddRefs` | three label refs. |
| `outOfRangeRef` | a ref of 100. |
| `emptyBatch` | a well-formed symbol table and no series. |
| `dupSymbols` | `["", "job", "job"]` and no series. |
| `noEmptyHead` | `["job"]` and no series. |

`upRefs` is the ref list `[1, 2, 3, 4]`, which resolves to `__name__="up"`, `job="api"`.

## `Prw/Theorems.lean`

Statements that the spec's rules support, checked either by a general argument imported from `Prw/Request.lean` or by running the validators on `Prw/Examples.lean`. Grouped by what they certify.

### Wire ranges, names, and the zero timestamp

`int64_bounds` checks the int64 endpoints and the two integers just outside them. `dunder_name_matches_legacy_label_regex` shows `__name__` matches the legacy label grammar and that the empty string matches neither grammar. `untyped_inference_cases` shows `requests_total` infers to a counter, while `requests` and `classic_bucket` infer to a gauge. `zero_timestamp_overloaded` shows sample-timestamp 0 means the Unix epoch and start-timestamp 0 means unset.

### Negotiation and the v1/v2 field trick

`v1_is_snappy_only` and `snappy_universally_supported` are the encoding matrix. `bare_content_type_is_not_v2` is the content-type matrix, including every v2 mode parameter. `user_cannot_set_reserved_headers` accepts `X-Scope-OrgID` and rejects `Content-Type` and `User-Agent`. `gzip_415_retries_to_supported_encoding` records the gzip-415 retry obligation next to "snappy is allowed for v2." `carveout_permits_the_mandated_gzip_retry` shows that, once 415 is exempted, the mandated gzip retry is not a banned 4xx retry.

`v2_payload_decoded_as_v1_is_empty` and `v1_payload_decoded_as_v2_is_empty` are `retained` of the two top-level field lists, both definitionally `[]`. `nested_timeseries_fields_collide` shows the nested series field lists have a non-empty intersection, so a future top-level collision would not be saved by the nested messages.

### Histograms

`bare_histogram_ok` and `custom_histogram_ok` accept the empty schema-0 histogram and the custom-bucket example. `both_bucket_encodings_rejected`, `negative_absolute_bucket_rejected`, `schema_9_rejected`, and `decreasing_custom_bounds_rejected` reject the four broken histograms in `Prw/Examples.lean`.

### Requests, mode by mode

`gauge_valid_in_every_mode` accepts the gauge under `none` (both timestamp readings), `stateless`, and `stateless-st`. `empty_batch_ok` accepts a request with no series. The symbol-table failures are `symbols_must_start_with_empty` and `duplicate_symbols_rejected`. Series-shape failures under `none` are `metadata_only_rejected`, `odd_label_refs_rejected`, `out_of_range_ref_rejected`, `unsorted_labels_rejected`, `duplicate_label_names_rejected`, `empty_series_label_rejected`, and `out_of_order_timestamps_rejected` (both readings).

`histogram_only_valid` accepts a histogram series with start timestamp 0 in `none` and `stateless`, and the same series with a non-zero start in `stateless-st`. `custom_request_valid_in_stateless_st` accepts the custom histogram under the strict timestamp reading in the strictest mode.

Mode differences:

- `exemplar_only_legal_in_none_only`
- `unspecified_type_rejected_in_stateless`
- `histogram_typed_float_samples_rejected_in_stateless`
- `classic_le_bucket_rejected_in_stateless`
- `counter_start_required_only_in_stateless_st`, including the positive case with start timestamp 500
- `stale_marker_exempt_from_start_timestamp`
- `gauge_without_start_ok_in_stateless_st`
- `summary_sum_and_count_require_start_quantile_does_not`

`mixed_on_one_series_invalid` rejects the unsplit mix in `none` and in `stateless`. `mixed_split_valid_in_strictest_mode` accepts the split mix in all three modes. `gauge_sends_one_sample` records the counts used by the Written-header argument. `mode_chain_on_stateless_st_gauge` applies the general nesting theorems to the gauge witness.

## `Prw/Inconsistencies.lean`

Each theorem is one finding. The comment on the theorem quotes the two sides. They fall into three groups.

### The two sentences cannot both be true

`written_header_rules_are_inconsistent` proves there is no interpretation that both maps every 2xx and 4xx with a missing Written header to 0 and refuses to do that for 202. The proof is that 202 is a 2xx. `repaired_interp_obeys_202_and_keeps_204` shows the reading that excludes 202: it obeys the MUST NOT, it still maps 204 and 400 to 0, and it does not satisfy the literal "every 2xx" sentence.

`sync_success_and_missing_header_disagree` proves that "a synchronous success wrote every sent element" and "a missing header means 0" produce different counts whenever the batch is non-empty. `gauge_sync_success_disagrees_with_missing_sample_header` instantiates that at `Examples.gaugeRequest`, which sends one sample. `reclassify_as_415_agrees_with_zero_not_with_success` shows the broken-receiver rule on `suspectV1Receiver`: the success rule says do not retry, the broken-receiver rule says treat the response as 415, and the 415 reading of the count agrees with 0.

`metric_name_recommendation_conflicts_with_reserved_prefix` proves no label list both contains a label named `__name__` (`recommendsMetricName`) and avoids every `__` prefix (`recommendsNoReservedPrefix`).

`distinct_comment_rejects_every_valid_mixed_request` is `split_must_contradicts_distinct_comment` stated for the executable mix check: a valid request that mixes float and histogram data under one label set fails `labelSetsUnique`. `mixed_encoding_is_possible` shows `Examples.mixedTwo` is valid in `stateless-st`, does mix, and fails uniqueness. So the clash is inhabited, including in the strictest mode.

`semver_claim_contradicts_mode_permission` proves `stOnly` is one of the three permitted receiver policies and that it does not accept every mode. The mode it rejects is `none`.

`blanket_4xx_ban_contradicts_gzip_415_retry` proves the clash that appears when the "except 429 and 415" parenthetical is dropped: the gzip 415 attempt is a 4xx, the spec says it must be retried, and a ban on every 4xx retry cannot do that. `Prw/Theorems.lean` shows the parenthetical removes the clash. This theorem documents that the exception is doing that work.

### An obligation that does not cover the case it creates

`retry_without_idempotency` proves `committedThen500` must be retried, had already committed data, and is outside `receiverMustBeIdempotent`.

`timestamp_order_readings_disagree` proves `nondecreasing [0, 0]` succeeds, `strictlyIncreasing [0, 0]` fails, and `Examples.duplicateTimestamps` is accepted under `OrderReading.weak` and rejected under `OrderReading.strict`.

`inferred_help_not_idempotent` proves `markInferredHelp` applied twice to `""` is a different string from applying it once, and that the first application is `(type inferred from untyped)`.

`empty_exemplar_label_accepted_series_label_rejected` proves `Examples.emptyExemplarLabel` is valid in `none` and in `stateless`, and `Examples.emptySeriesLabel` is invalid in `none`.

`start_after_sample_time_accepted` proves `Examples.startAfterSample` is valid in `none` and in `stateless-st` under the strict timestamp reading.

`stale_histogram_must_has_no_legal_carrier` puts `histogramDiscontinuationRequiresMarker` next to `bitsAllowed`: the sample value may carry the stale bits, and the histogram sum, count, zero count, and zero threshold may not.

## Reading a proof

A finding about every request is a `Prop` theorem with an explicit proof script. A finding about one payload is `requestWF ... = true` or `= false`, closed by `native_decide`, which compiles the validator and runs it on that constant. The logical step that turns "this payload mixes and is valid" into "the distinct-series comment rejects a required encoding" is `split_must_contradicts_distinct_comment`, and that step is a kernel proof, not an evaluation.

When a theorem mentions a repaired definition (`repairedInterp`, `carveoutRetry`), the repair is a definition in the file, introduced so the proof can say which edit would make the two sentences agree. The contradiction theorem beside it is the claim about the text as written.
