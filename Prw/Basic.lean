/-
Shared types for the Prometheus Remote-Write 2.0 model (spec 2.0-rc.7).

RFC 2119 words used by the spec are encoded as follows:
* MUST / MUST NOT / SHALL become `Bool` validity or obligation predicates.
* SHOULD / SHOULD NOT are separate recommendation predicates, so two
  recommendations can be proved jointly unsatisfiable.
-/

namespace Prw

/-- IEEE-754 binary64 bit pattern. Equality is bit equality, so the stale
marker `0x7ff0000000000002` is distinct from every other NaN. -/
abbrev FloatBits := UInt64

/-- Stale-marker NaN. Spec: "Stale markers MUST be signalled by the special NaN
value `0x7ff0000000000002`." -/
def staleNaN : FloatBits := 0x7ff0000000000002

def isStaleBits (b : FloatBits) : Bool :=
  b == staleNaN

def isInt64 (n : Int) : Bool :=
  (-9223372036854775808 : Int) ≤ n && n ≤ (9223372036854775807 : Int)

def isInt32 (n : Int) : Bool :=
  (-2147483648 : Int) ≤ n && n ≤ (2147483647 : Int)

def isUInt32 (n : Nat) : Bool :=
  n < 4294967296

def isUInt64 (n : Nat) : Bool :=
  n < 2 ^ 64

inductive MetricType where
  | unspecified
  | counter
  | gauge
  | histogram
  | gaugeHistogram
  | summary
  | info
  | stateset
deriving DecidableEq, Repr, Inhabited

/-- `none` is the default (omitted `;mode=` or `;mode=none`).
`stateless` and `stateless-st` are the two stricter modes. -/
inductive Mode where
  | none
  | stateless
  | statelessSt
deriving DecidableEq, Repr, Inhabited

/-- Legacy metric-name recommendation `[a-zA-Z_:]([a-zA-Z0-9_:])*`. -/
def isLegacyMetricName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => start c && cs.all cont
where
  start (c : Char) : Bool := c.isAlpha || c == '_' || c == ':'
  cont (c : Char) : Bool := c.isAlphanum || c == '_' || c == ':'

/-- Legacy label-name recommendation `[a-zA-Z_]([a-zA-Z0-9_])*`. -/
def isLegacyLabelName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => start c && cs.all cont
where
  start (c : Char) : Bool := c.isAlpha || c == '_'
  cont (c : Char) : Bool := c.isAlphanum || c == '_'

def hasDunderPrefix (s : String) : Bool :=
  s.startsWith "__"

/-- `stateless` / `stateless-st` help annotation for an inferred type. -/
def markInferredHelp (help : String) : String :=
  if help == "" then "(type inferred from untyped)"
  else help ++ " (type inferred from untyped)"

/-- Unknown type fallback: `_total` becomes a counter, everything else a gauge. -/
def inferUntypedType (metricName : String) : MetricType :=
  if metricName.endsWith "_total" then .counter else .gauge

def nondecreasing : List Int → Bool
  | [] | [_] => true
  | a :: b :: rest => a ≤ b && nondecreasing (b :: rest)

def strictlyIncreasing : List Int → Bool
  | [] | [_] => true
  | a :: b :: rest => a < b && strictlyIncreasing (b :: rest)

def nodupStrings : List String → Bool
  | [] => true
  | a :: l => !(l.contains a) && nodupStrings l

/-- `symbols` MUST be present, MUST start with `""`, and MUST be deduplicated. -/
def symbolsWF (symbols : List String) : Bool :=
  match symbols with
  | [] => false
  | s :: _ => (s == "") && nodupStrings symbols

def refInRange (symbols : List String) (r : Nat) : Bool :=
  isUInt32 r && r < symbols.length

theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  rw [Bool.and_eq_true] at h
  exact h

theorem bool_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [Bool.and_eq_true]
  exact ⟨ha, hb⟩

theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  rw [Bool.or_eq_true] at h
  exact h

theorem isEmpty_eq_true_iff {α : Type} {l : List α} : l.isEmpty = true ↔ l = [] := by
  cases l <;> simp

theorem nodup_get_unique
    {α : Type} {l : List α} (h : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (heq : l[i] = l[j]) : i = j := by
  have hpw := (List.pairwise_iff_getElem (R := (· ≠ ·))).mp h
  rcases Nat.lt_or_ge i j with hlt | hge
  · exact absurd heq (hpw i j hi hj hlt)
  · rcases Nat.eq_or_lt_of_le hge with heqij | hlt
    · exact heqij.symm
    · exact absurd heq.symm (hpw j i hj hi hlt)

theorem pairwise_on_mem
    {α : Type} {R : α → α → Prop} {l : List α}
    (h : List.Pairwise R l) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  obtain ⟨i, hi, hia⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, hjb⟩ := List.mem_iff_getElem.mp hb
  have hidx : i ≠ j := by
    intro heqij
    subst heqij
    exact hne (hia.symm.trans hjb)
  have hpw := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_or_ge i j with hlt | hge
  · left
    have hR := hpw i j hi hj hlt
    rw [hia, hjb] at hR
    exact hR
  · right
    have hlt : j < i := Nat.lt_of_le_of_ne hge (Ne.symm hidx)
    have hR := hpw j i hj hi hlt
    rw [hjb, hia] at hR
    exact hR

theorem nodupStrings_nodup : ∀ l, nodupStrings l = true → l.Nodup
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    unfold nodupStrings at h
    obtain ⟨hnot, hrest⟩ := bool_and_elim h
    have hnin : a ∉ l := by
      intro hin
      have hc : l.contains a = true := List.contains_iff_mem.mpr hin
      rw [hc] at hnot
      simp at hnot
    exact List.nodup_cons.mpr ⟨hnin, nodupStrings_nodup l hrest⟩

theorem head_is_get {α : Type} {l : List α} {a : α} (h : l.head? = some a) :
    ∃ h0 : 0 < l.length, l[0] = a := by
  cases l with
  | nil => simp at h
  | cons b t =>
    simp at h
    subst h
    exact ⟨Nat.zero_lt_succ _, rfl⟩

/-- Dedup plus "the first symbol is `""`" makes the empty string resolve at
index 0 and nowhere else. Optional metadata refs therefore have one encoding. -/
theorem empty_string_only_at_zero
    {symbols : List String} (h : symbolsWF symbols = true)
    {i : Nat} (hi : i < symbols.length) (he : symbols[i] = "") : i = 0 := by
  have hnd : symbols.Nodup := by
    cases symbols with
    | nil =>
      dsimp [symbolsWF] at h
      cases h
    | cons s rest =>
      dsimp [symbolsWF] at h
      obtain ⟨_, hdup⟩ := bool_and_elim h
      exact nodupStrings_nodup (s :: rest) hdup
  have hhead : symbols.head? = some "" := by
    cases symbols with
    | nil =>
      dsimp [symbolsWF] at h
      cases h
    | cons s rest =>
      dsimp [symbolsWF] at h
      obtain ⟨hs, _⟩ := bool_and_elim h
      have : s = "" := eq_of_beq hs
      simp [this]
  obtain ⟨h0, hget0⟩ := head_is_get hhead
  exact nodup_get_unique hnd hi h0 (by rw [he, hget0])

end Prw
