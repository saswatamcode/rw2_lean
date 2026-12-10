import Prw.Histogram
import Prw.Request

/-
Closed requests used as witnesses. The symbol table is deduplicated and starts
with `""`. Label names are ordered by Unicode code point, which matches
UTF-8 lexicographic order (`_` before letters, so `__name__` sorts first).

0  ""
1  __name__
2  up
3  job
4  api
5  process start
6  seconds
7  trace_id
8  abc
9  requests_total
10 rpc_duration_sum
11 rpc_duration_count
12 rpc_duration
13 quantile
14 0.99
15 classic_bucket
16 le
17 +Inf
-/

namespace Prw.Examples

def symbols : List String := [
  "",
  "__name__",
  "up",
  "job",
  "api",
  "process start",
  "seconds",
  "trace_id",
  "abc",
  "requests_total",
  "rpc_duration_sum",
  "rpc_duration_count",
  "rpc_duration",
  "quantile",
  "0.99",
  "classic_bucket",
  "le",
  "+Inf"
]

def series (labelRefs : List Nat) (samples : List Sample)
    (histograms : List Histogram := [])
    (exemplars : List Exemplar := [])
    (ty : MetricType := .gauge)
    (helpRef : Nat := 5)
    (unitRef : Nat := 6) : TimeSeries where
  labelRefs := labelRefs
  samples := samples
  histograms := histograms
  exemplars := exemplars
  metadata := { type := ty, helpRef := helpRef, unitRef := unitRef }

def req (timeseries : List TimeSeries) : Request where
  symbols := symbols
  timeseries := timeseries

def upRefs : List Nat := [1, 2, 3, 4]

def gaugeRequest : Request :=
  req [series upRefs [Sample.ofTs 1000]]

def counterRequest (start : Int) (value : FloatBits := 0) : Request :=
  req [series [1, 9] [Sample.ofTs 1000 (startTimestamp := start) (value := value)]
    (ty := .counter)]

def staleCounter : Request :=
  counterRequest 0 staleNaN

def histogramOnly (start : Int) : Request :=
  req [series upRefs [] (histograms := [Histogram.bare 1000 start]) (ty := .histogram)]

def customHist : Histogram where
  count := some (.int 7)
  sum := 0
  schema := -53
  zeroThreshold := 0
  zeroCount := some (.int 0)
  negativeSpans := []
  negativeDeltas := []
  negativeCounts := []
  positiveSpans := [{ offset := 0, length := 3 }]
  positiveDeltas := [2, 0, 1]
  positiveCounts := []
  resetHint := .no
  timestamp := 1000
  customValues := [0, 10, 20]
  startTimestamp := 100

def customRequest : Request :=
  req [series upRefs [] (histograms := [customHist]) (ty := .histogram)]

def bothBuckets : Histogram :=
  { Histogram.bare 1000 0 with
    positiveSpans := [{ offset := 0, length := 1 }]
    positiveDeltas := [1]
    positiveCounts := [0] }

def negDeltaHist : Histogram :=
  { Histogram.bare 1000 0 with
    positiveSpans := [{ offset := 0, length := 1 }]
    positiveDeltas := [-1] }

def badSchemaHist : Histogram :=
  { Histogram.bare 1000 0 with schema := 9 }

def badCustomHist : Histogram :=
  { customHist with customValues := [10, 0] }

def histRequest (h : Histogram) (ty : MetricType := .histogram) : Request :=
  req [series upRefs [] (histograms := [h]) (ty := ty)]

def mixedTwo : Request :=
  req [
    series upRefs [Sample.ofTs 1000] (ty := .gauge),
    series upRefs [] (histograms := [Histogram.bare 2000 500]) (ty := .histogram)
  ]

def mixedOne : Request :=
  req [series upRefs [Sample.ofTs 1000]
    (histograms := [Histogram.bare 2000 500]) (ty := .gauge)]

def exemplarOnly : Request :=
  req [series upRefs [] (exemplars := [Exemplar.make [7, 8] 1000])]

def emptyExemplarLabel : Request :=
  req [series upRefs [Sample.ofTs 1000] (exemplars := [Exemplar.make [0, 0] 1000])]

def emptySeriesLabel : Request :=
  req [series [0, 2] [Sample.ofTs 1000]]

def metadataOnly : Request :=
  req [series upRefs []]

def unspecifiedType : Request :=
  req [series upRefs [Sample.ofTs 1000] (ty := .unspecified)]

def histogramTypedFloat : Request :=
  req [series upRefs [Sample.ofTs 1000] (ty := .histogram)]

/-- `__name__`, `job`, `le` — already in lexicographic order. -/
def classicBucket : Request :=
  req [series [1, 15, 3, 4, 16, 17] [Sample.ofTs 1000] (ty := .counter)]

def summarySum : Request :=
  req [series [1, 10] [Sample.ofTs 1000] (ty := .summary)]

def summaryQuantile : Request :=
  req [series [1, 12, 13, 14] [Sample.ofTs 1000] (ty := .summary)]

def summaryCount : Request :=
  req [series [1, 11] [Sample.ofTs 1000] (ty := .summary)]

def duplicateTimestamps : Request :=
  req [series upRefs [Sample.ofTs 1000, Sample.ofTs 1000]]

def outOfOrder : Request :=
  req [series upRefs [Sample.ofTs 2000, Sample.ofTs 1000]]

def startAfterSample : Request :=
  req [series upRefs [Sample.ofTs 1000 (startTimestamp := 5000)]]

def unsortedLabels : Request :=
  req [series [3, 4, 1, 2] [Sample.ofTs 1000]]

def duplicateLabelNames : Request :=
  req [series [1, 2, 1, 4] [Sample.ofTs 1000]]

def oddRefs : Request :=
  req [series [1, 2, 3] [Sample.ofTs 1000]]

def outOfRangeRef : Request :=
  req [series [1, 100] [Sample.ofTs 1000]]

def emptyBatch : Request :=
  req []

def dupSymbols : Request where
  symbols := ["", "job", "job"]
  timeseries := []

def noEmptyHead : Request where
  symbols := ["job"]
  timeseries := []

end Prw.Examples
