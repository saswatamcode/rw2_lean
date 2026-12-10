import Prw.Basic

/-
HTTP content negotiation, retry, and `X-Prometheus-Remote-Write-*-Written`
rules from Remote-Write 2.0-rc.7.

Status codes that the spec names are the only ones in this model. "4xx" and
"5xx" and "2xx" below mean those named codes, not every integer in the range.
-/

namespace Prw

inductive Status where
  | ok
  | accepted
  | noContent
  | badRequest
  | unsupported
  | tooManyRequests
  | serverError
deriving DecidableEq, Repr, Inhabited

def is2xx : Status → Bool
  | .ok | .accepted | .noContent => true
  | _ => false

def is4xx : Status → Bool
  | .badRequest | .unsupported | .tooManyRequests => true
  | _ => false

def is5xx : Status → Bool
  | .serverError => true
  | _ => false

/-- Non-202 2xx: the receiver finished synchronously. -/
def isSync2xx (s : Status) : Bool :=
  is2xx s && s != .accepted

theorem accepted_is_2xx : is2xx .accepted = true := rfl

theorem accepted_is_not_sync : isSync2xx .accepted = false := rfl

theorem ok_is_sync : isSync2xx .ok = true := rfl

inductive Encoding where
  | snappy
  | gzip
  | zstd
deriving DecidableEq, Repr

inductive Payload where
  | v1
  | v2
deriving DecidableEq, Repr

/-- v1 stays snappy-only. v2 may use snappy, gzip, or zstd. Both MUST support snappy. -/
def encodingAllowed (p : Payload) (e : Encoding) : Bool :=
  match p, e with
  | .v1, .snappy => true
  | .v1, _ => false
  | .v2, _ => true

inductive ContentType where
  | bare
  | v1
  | v2 (mode : Option Mode)
deriving DecidableEq, Repr

/-- Bare `application/x-protobuf` is the 1.0 content type only. -/
def contentTypeAllowed (p : Payload) (ct : ContentType) : Bool :=
  match p, ct with
  | .v1, .bare | .v1, .v1 => true
  | .v2, .v2 _ => true
  | _, _ => false

def isReservedHeader : String → Bool
  | "Content-Encoding" | "Content-Type" | "X-Prometheus-Remote-Write-Version" | "User-Agent" => true
  | _ => false

/-- Callers MUST NOT be able to set the reserved headers. -/
def userHeadersAllowed (names : List String) : Bool :=
  names.all fun n => !isReservedHeader n

/-- Partial writes are non-2xx. Permanent invalid data is 400; a partial write
the receiver wants retried is 5xx or 429. -/
def partialStatusOK : Status → Bool
  | .badRequest | .tooManyRequests | .serverError => true
  | _ => false

theorem partial_never_2xx (s : Status) (h : partialStatusOK s = true) : is2xx s = false := by
  cases s <;> first
    | exact rfl
    | cases h

/-- Senders MUST retry 5xx. 2xx, including 202, is not in that obligation. -/
def senderMustRetryStatus (s : Status) : Bool :=
  is5xx s

theorem success_is_not_retried (s : Status) (h : is2xx s = true) :
    senderMustRetryStatus s = false := by
  cases s <;> first
    | exact rfl
    | cases h

/-- Sender interpretation of a missing `X-Prometheus-Remote-Write-*-Written`
header. `some 0` means "assume nothing of this kind was written". -/
abbrev WrittenInterp := Status → Option Nat

/-- Literal sentence: on a 2xx or a 4xx, a missing Written header means 0.
202 is a 2xx, so this includes 202. -/
def literalMissingMeansZero (i : WrittenInterp) : Prop :=
  ∀ s, is2xx s = true ∨ is4xx s = true → i s = some 0

/-- "Senders MUST NOT assume the same when receiving `202 Accepted`." -/
def mustNotAssumeZeroOn202 (i : WrittenInterp) : Prop :=
  i .accepted ≠ some 0

/-- The 202 exception, applied to the literal rule. 204 and 400 still mean 0. -/
def repairedInterp (s : Status) : Option Nat :=
  if (is2xx s || is4xx s) && s != .accepted then some 0 else none

/-- Synchronous success writes every sent element. A missing header is defined
to mean zero. These are different numbers whenever the batch was non-empty. -/
def writtenOnSyncSuccess (sent : Nat) : Nat := sent

def writtenOnMissingHeader : Nat := 0

/-- Reclassifying the response as 415 agrees with "nothing was written". -/
def writtenOn415 : Nat := 0

inductive RetryDecision where
  | doNot
  | as415
deriving DecidableEq, Repr

structure Observation where
  status : Status
  wroteHeader : Bool
  sentV2 : Bool
deriving DecidableEq, Repr

/-- A non-202 2xx is success, and success is not retried. -/
def successRetry (o : Observation) : Option RetryDecision :=
  if isSync2xx o.status then some .doNot else none

/-- v2 request, non-202 2xx, and no Written headers: SHOULD assume 415. -/
def brokenRetry (o : Observation) : Option RetryDecision :=
  if o.sentV2 && isSync2xx o.status && !o.wroteHeader then some .as415 else none

def suspectV1Receiver : Observation where
  status := .ok
  wroteHeader := false
  sentV2 := true

structure Attempt where
  encoding : Encoding
  status : Status
deriving DecidableEq, Repr

/-- Gzip or zstd rejected with 415 MUST be retried with another allowed encoding. -/
def mustRetryGzip415 (a : Attempt) : Prop :=
  a.status = .unsupported ∧ (a.encoding = .gzip ∨ a.encoding = .zstd)

/-- Reading "MUST NOT retry on a 4xx" without the 429/415 parenthetical. -/
def blanket4xxBan (retry : Attempt → Prop) : Prop :=
  ∀ a, is4xx a.status = true → ¬ retry a

/-- Retry rules with the 429 and 415 carve-out restored. -/
def carveoutRetry (a : Attempt) : Prop :=
  a.status = .serverError ∨
    a.status = .tooManyRequests ∨
    (a.status = .unsupported ∧ (a.encoding = .gzip ∨ a.encoding = .zstd))

def bannedDespiteCarveout (a : Attempt) : Prop :=
  is4xx a.status = true ∧
    a.status ≠ .tooManyRequests ∧
    a.status ≠ .unsupported ∧
    carveoutRetry a

structure ServerReply where
  status : Status
  /-- At least one sample was already committed before the error. -/
  committed : Bool
  /-- This 5xx/429 is the spec's "retry this partial write" case. -/
  partialRetry : Bool
deriving DecidableEq, Repr

/-- Senders MUST retry every 5xx, not only partial-write 5xx. -/
def senderMustRetry (r : ServerReply) : Prop :=
  is5xx r.status = true

/-- Idempotency is required only when the receiver asks for a partial retry. -/
def receiverMustBeIdempotent (r : ServerReply) : Prop :=
  r.partialRetry = true ∧ (is5xx r.status = true ∨ r.status = .tooManyRequests)

def committedThen500 : ServerReply where
  status := .serverError
  committed := true
  partialRetry := false

/-- Top-level protobuf field numbers that carry data.
v1 `WriteRequest`: timeseries = 1, metadata = 3 (2 is reserved).
v2 `Request`: symbols = 4, timeseries = 5 (1–3 are reserved). -/
def v1WriteRequestFields : List Nat := [1, 3]

def v2RequestFields : List Nat := [4, 5]

/-- Nested `TimeSeries` field numbers. These are not reserved against each other. -/
def v1TimeSeriesFields : List Nat := [1, 2, 3, 4]

def v2TimeSeriesFields : List Nat := [1, 2, 3, 4, 5]

def retained (schema present : List Nat) : List Nat :=
  present.filter fun f => schema.contains f

structure ReceiverPolicy where
  accepts : Mode → Bool

def readsEverySender (p : ReceiverPolicy) : Prop :=
  ∀ m, p.accepts m = true

/-- The three receiver policies the modes section explicitly permits. -/
def permitted (p : ReceiverPolicy) : Prop :=
  (∀ m, p.accepts m = true) ∨
    (p.accepts .none = false ∧ p.accepts .stateless = true ∧ p.accepts .statelessSt = true) ∨
    (p.accepts .none = false ∧ p.accepts .stateless = false ∧ p.accepts .statelessSt = true)

def stOnly : ReceiverPolicy where
  accepts
    | .statelessSt => true
    | _ => false

/-- Where the stale-marker bit pattern is allowed to appear.
The spec names it as the sample value and says it MUST NOT be used otherwise. -/
inductive StaleLocation where
  | sampleValue
  | histogramSum
  | histogramCount
  | histogramZeroCount
  | histogramZeroThreshold
deriving DecidableEq, Repr

def bitsAllowed : StaleLocation → Bool
  | .sampleValue => true
  | _ => false

/-- The discontinuation paragraph covers histogram series as well as float series. -/
def histogramDiscontinuationRequiresMarker : Bool := true

inductive TimestampMeaning where
  | unixEpochMs
  | unset
deriving DecidableEq, Repr

/-- `Sample.timestamp = 0` is the Unix epoch. `start_timestamp = 0` is unset. -/
def readSampleTimestamp : Int → TimestampMeaning :=
  fun _ => .unixEpochMs

def readStartTimestamp : Int → TimestampMeaning
  | 0 => .unset
  | _ => .unixEpochMs

end Prw
