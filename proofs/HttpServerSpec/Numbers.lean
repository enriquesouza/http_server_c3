import HttpServerSpec.Emit

namespace HttpServerSpec.Numbers

open HttpServerSpec.Emit

/-!
  Formal specification, byte-exact executable model, proofs, and conformance
  vectors for numeric parsing and query integer rejection texts in `http_server_c3`:
  - `read_the_whole_number_from_the_text_span` (`src/request.c3`)
  - `parse_the_content_length` (`src/request.c3`)
  - `parse_the_chunk_size` (`src/request.c3`)
  - `parse_the_query_integer` and `query_integer_parse_error_text` (`src/extractor_rejections.c3`)
-/

-- ============================================================================
-- 1. Platform Constants & Byte Predicates (mirroring `std::core::ascii`)
-- ============================================================================

def longMin : Int := -9223372036854775808

def longMax : Int := 9223372036854775807

def isLongRange (n : Int) : Prop := longMin ≤ n ∧ n ≤ longMax

def chunkSizeSanityBound : Int := 72057594037927936

def chunkSizeMaxAccepted : Int := 1152921504606846991

def extractorRejectionTextCapacity : Nat := 256

def isDigitByte (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

def isXdigitByte (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) ||
  (65 ≤ b.toNat && b.toNat ≤ 70) ||
  (97 ≤ b.toNat && b.toNat ≤ 102)

def isCntrlByte (b : UInt8) : Bool :=
  b.toNat < 32 || b.toNat == 127

def isTabByte (b : UInt8) : Bool := b == 9

def isPlusByte (b : UInt8) : Bool := b == 43

def isMinusByte (b : UInt8) : Bool := b == 45

def isSemicolonByte (b : UInt8) : Bool := b == 59

def digitValue (b : UInt8) : Nat := b.toNat - 48

def hexValue (b : UInt8) : Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then b.toNat - 48
  else if 65 ≤ b.toNat && b.toNat ≤ 70 then b.toNat - 55
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then b.toNat - 87
  else 255

-- ============================================================================
-- 2. Executable Models (byte-for-byte mirror of C3 + `std::core::string`)
-- ============================================================================

def parseDecPosAux (acc : Int) : List UInt8 → Option Int
  | [] => some acc
  | b :: bs =>
    let next := acc * 10 + (digitValue b : Int)
    if next > longMax then none else parseDecPosAux next bs

def parseDecNegAux (acc : Int) : List UInt8 → Option Int
  | [] => some acc
  | b :: bs =>
    let next := acc * 10 - (digitValue b : Int)
    if next < longMin then none else parseDecNegAux next bs

def parseHexAux (acc : Int) : List UInt8 → Option Int
  | [] => some acc
  | b :: bs =>
    let next := acc * 16 + (hexValue b : Int)
    if next > longMax then none else parseHexAux next bs

def readWholeNumber (bytes : List UInt8) : Option Int :=
  match bytes with
  | [] => none
  | b :: rest =>
    let isNeg := isMinusByte b
    let hasSign := isPlusByte b || isNeg
    let digitRun := if hasSign then rest else bytes
    if digitRun.isEmpty then none
    else if !(digitRun.all isDigitByte) then none
    else if isNeg then parseDecNegAux 0 digitRun
    else parseDecPosAux 0 digitRun

def parseContentLength (bytes : List UInt8) : Option Int :=
  if bytes.isEmpty then none
  else if !(bytes.all isDigitByte) then none
  else parseDecPosAux 0 bytes

def splitAtSemicolon : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: bs =>
    if isSemicolonByte b then ([], b :: bs)
    else
      let (hexPart, extPart) := splitAtSemicolon bs
      (b :: hexPart, extPart)

def parseChunkSize (bytes : List UInt8) : Option Int :=
  let (hexSpan, extSpan) := splitAtSemicolon bytes
  if hexSpan.isEmpty then none
  else if !(hexSpan.all isXdigitByte) then none
  else
    match parseHexAux 0 hexSpan with
    | none => none
    | some parsedSize =>
      if parsedSize / 16 > chunkSizeSanityBound then none
      else if extSpan.any (fun b => !isTabByte b && isCntrlByte b) then none
      else some parsedSize

inductive QueryIntFault where
  | empty
  | invalidDigit
  | tooLarge
  | tooSmall
  deriving DecidableEq, Repr

inductive QueryIntOutcome where
  | ok (val : Int)
  | err (fault : QueryIntFault)
  deriving DecidableEq, Repr

def queryIntegerParseErrorText : QueryIntFault → String
  | .empty => "cannot parse integer from empty string"
  | .invalidDigit => "invalid digit found in string"
  | .tooLarge => "number too large to fit in target type"
  | .tooSmall => "number too small to fit in target type"

def queryIntegerRejectionText (f : QueryIntFault) : String :=
  "Query deserialize error: " ++ queryIntegerParseErrorText f

def parseQueryInteger (bytes : List UInt8) (minVal maxVal : Int) : QueryIntOutcome :=
  match bytes with
  | [] => .err .empty
  | b :: rest =>
    let isNeg := isMinusByte b
    let hasSign := isPlusByte b || isNeg
    let digitRun := if hasSign then rest else bytes
    if digitRun.isEmpty || !(digitRun.all isDigitByte) then .err .invalidDigit
    else
      let parsed := if isNeg then parseDecNegAux 0 digitRun else parseDecPosAux 0 digitRun
      match parsed with
      | none => if isNeg then .err .tooSmall else .err .tooLarge
      | some n =>
        if n < minVal then .err .tooSmall
        else if n > maxVal then .err .tooLarge
        else .ok n

-- ============================================================================
-- 3. Declarative Specifications (loop-independent mathematical / security specs)
-- ============================================================================

def evalDecimal : List UInt8 → Nat
  | [] => 0
  | b :: bs => digitValue b * (10 ^ bs.length) + evalDecimal bs

def evalHex : List UInt8 → Nat
  | [] => 0
  | b :: bs => hexValue b * (16 ^ bs.length) + evalHex bs

def ValidWholeNumberSyntax (bytes : List UInt8) : Prop :=
  (bytes ≠ [] ∧ ∀ b ∈ bytes, isDigitByte b = true) ∨
  (∃ digits, bytes = 43 :: digits ∧ digits ≠ [] ∧ ∀ b ∈ digits, isDigitByte b = true) ∨
  (∃ digits, bytes = 45 :: digits ∧ digits ≠ [] ∧ ∀ b ∈ digits, isDigitByte b = true)

def wholeNumberMathValue (bytes : List UInt8) : Int :=
  match bytes with
  | 45 :: rest => -(evalDecimal rest : Int)
  | 43 :: rest => (evalDecimal rest : Int)
  | _ => (evalDecimal bytes : Int)

def WholeNumberSpec (bytes : List UInt8) (res : Option Int) : Prop :=
  ∀ v, res = some v ↔ ValidWholeNumberSyntax bytes ∧ v = wholeNumberMathValue bytes ∧ isLongRange v

def ValidContentLengthSyntax (bytes : List UInt8) : Prop :=
  bytes ≠ [] ∧ ∀ b ∈ bytes, isDigitByte b = true

def ContentLengthSpec (bytes : List UInt8) (res : Option Int) : Prop :=
  ∀ v, res = some v ↔ ValidContentLengthSyntax bytes ∧ v = (evalDecimal bytes : Int) ∧ 0 ≤ v ∧ v ≤ longMax

def ChunkLineDecomposition (bytes hex ext : List UInt8) : Prop :=
  bytes = hex ++ ext ∧ (∀ b ∈ hex, b ≠ 59) ∧ (ext = [] ∨ ∃ rest, ext = 59 :: rest)

def ValidChunkHexPrefix (hex : List UInt8) : Prop :=
  hex ≠ [] ∧ ∀ b ∈ hex, isXdigitByte b = true

def SafeChunkExt (ext : List UInt8) : Prop :=
  ∀ b ∈ ext, b = 9 ∨ isCntrlByte b = false

def ChunkSizeSpec (bytes : List UInt8) (res : Option Int) : Prop :=
  ∀ v, res = some v ↔
    ∃ hex ext,
      ChunkLineDecomposition bytes hex ext ∧
      ValidChunkHexPrefix hex ∧
      SafeChunkExt ext ∧
      v = (evalHex hex : Int) ∧
      0 ≤ v ∧ v ≤ chunkSizeMaxAccepted

def QueryIntSpec (bytes : List UInt8) (minVal maxVal : Int) (out : QueryIntOutcome) : Prop :=
  (out = .err .empty ↔ bytes = []) ∧
  (out = .err .invalidDigit ↔ bytes ≠ [] ∧ ¬ ValidWholeNumberSyntax bytes) ∧
  (out = .err .tooSmall ↔
    ValidWholeNumberSyntax bytes ∧
    (wholeNumberMathValue bytes < longMin ∨
      (isLongRange (wholeNumberMathValue bytes) ∧ wholeNumberMathValue bytes < minVal))) ∧
  (out = .err .tooLarge ↔
    ValidWholeNumberSyntax bytes ∧
    (wholeNumberMathValue bytes > longMax ∨
      (isLongRange (wholeNumberMathValue bytes) ∧
       wholeNumberMathValue bytes ≥ minVal ∧
       wholeNumberMathValue bytes > maxVal))) ∧
  (∀ v, out = .ok v ↔
    ValidWholeNumberSyntax bytes ∧
    v = wholeNumberMathValue bytes ∧
    isLongRange v ∧ minVal ≤ v ∧ v ≤ maxVal)

-- ============================================================================
-- 4. Foundational Lemmas (stepwise overflow vs mathematical place value)
-- ============================================================================

private theorem digitValue_le_nine {b : UInt8} (hb : isDigitByte b = true) :
    digitValue b ≤ 9 := by
  simp [isDigitByte, digitValue] at hb ⊢
  omega

private theorem hexValue_le_fifteen {b : UInt8} (hb : isXdigitByte b = true) :
    hexValue b ≤ 15 := by
  simp only [isXdigitByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have h0 : (48 ≤ b.toNat && b.toNat ≤ 57) = true := by simp [h1, h2]
    simp only [hexValue, h0, ↓reduceIte]; omega
  · have h0 : (65 ≤ b.toNat && b.toNat ≤ 70) = true := by simp [h1, h2]
    have hf : (48 ≤ b.toNat && b.toNat ≤ 57) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hexValue, hf, h0, ↓reduceIte, Bool.false_eq_true]; omega
  · have h0 : (97 ≤ b.toNat && b.toNat ≤ 102) = true := by simp [h1, h2]
    have hf1 : (48 ≤ b.toNat && b.toNat ≤ 57) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hf2 : (65 ≤ b.toNat && b.toNat ≤ 70) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hexValue, hf1, hf2, h0, ↓reduceIte, Bool.false_eq_true]; omega

private theorem pow_pos_nat (base n : Nat) (hb : 1 ≤ base) : 1 ≤ base ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hb

private theorem parseDecPosAux_iff (ds : List UInt8) (acc : Int)
    (hacc0 : 0 ≤ acc) (haccMax : acc ≤ longMax)
    (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ∀ v, parseDecPosAux acc ds = some v ↔
      v = acc * ((10 ^ ds.length : Nat) : Int) + (evalDecimal ds : Int) ∧ v ≤ longMax := by
  induction ds generalizing acc with
  | nil =>
    intro v
    simp [parseDecPosAux, evalDecimal]
    omega
  | cons b bs ih =>
    intro v
    have hb : isDigitByte b = true := hds b (by simp)
    have hbs : ∀ x ∈ bs, isDigitByte x = true := fun x hx => hds x (by simp [hx])
    have hdv : digitValue b ≤ 9 := digitValue_le_nine hb
    have hpow : (1 : Int) ≤ ((10 ^ bs.length : Nat) : Int) := by
      have hp := pow_pos_nat 10 bs.length (by decide)
      omega
    have heval : (0 : Int) ≤ (evalDecimal bs : Int) := Int.natCast_nonneg _
    have hlen : ((10 ^ (b :: bs).length : Nat) : Int) = 10 * ((10 ^ bs.length : Nat) : Int) := by
      simp [List.length_cons, Nat.pow_succ]
      omega
    have halg :
        (acc * 10 + (digitValue b : Int)) * ((10 ^ bs.length : Nat) : Int) + (evalDecimal bs : Int) =
        acc * ((10 ^ (b :: bs).length : Nat) : Int) + (evalDecimal (b :: bs) : Int) := by
      rw [hlen, Int.add_mul, Int.mul_assoc]
      simp [evalDecimal]
      omega
    simp only [parseDecPosAux]
    by_cases hgt : acc * 10 + (digitValue b : Int) > longMax
    · simp only [hgt, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hv
      rw [← halg] at hv
      have hmul : (acc * 10 + (digitValue b : Int)) * ((10 ^ bs.length : Nat) : Int) ≥
          (acc * 10 + (digitValue b : Int)) * 1 := by
        exact Int.mul_le_mul_of_nonneg_left hpow (by omega)
      omega
    · simp only [hgt, ↓reduceIte]
      have hnext0 : 0 ≤ acc * 10 + (digitValue b : Int) := by omega
      have hnextMax : acc * 10 + (digitValue b : Int) ≤ longMax := by omega
      rw [ih (acc * 10 + (digitValue b : Int)) hnext0 hnextMax hbs v, halg]

private theorem parseDecNegAux_iff (ds : List UInt8) (acc : Int)
    (haccMin : longMin ≤ acc) (hacc0 : acc ≤ 0)
    (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ∀ v, parseDecNegAux acc ds = some v ↔
      v = acc * ((10 ^ ds.length : Nat) : Int) - (evalDecimal ds : Int) ∧ longMin ≤ v := by
  induction ds generalizing acc with
  | nil =>
    intro v
    simp [parseDecNegAux, evalDecimal]
    omega
  | cons b bs ih =>
    intro v
    have hb : isDigitByte b = true := hds b (by simp)
    have hbs : ∀ x ∈ bs, isDigitByte x = true := fun x hx => hds x (by simp [hx])
    have hpow : (1 : Int) ≤ ((10 ^ bs.length : Nat) : Int) := by
      have hp := pow_pos_nat 10 bs.length (by decide)
      omega
    have heval : (0 : Int) ≤ (evalDecimal bs : Int) := Int.natCast_nonneg _
    have hlen : ((10 ^ (b :: bs).length : Nat) : Int) = 10 * ((10 ^ bs.length : Nat) : Int) := by
      simp [List.length_cons, Nat.pow_succ]
      omega
    have halg :
        (acc * 10 - (digitValue b : Int)) * ((10 ^ bs.length : Nat) : Int) - (evalDecimal bs : Int) =
        acc * ((10 ^ (b :: bs).length : Nat) : Int) - (evalDecimal (b :: bs) : Int) := by
      rw [hlen, Int.sub_mul, Int.mul_assoc]
      simp [evalDecimal]
      omega
    simp only [parseDecNegAux]
    by_cases hlt : acc * 10 - (digitValue b : Int) < longMin
    · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hv
      rw [← halg] at hv
      have hneg : acc * 10 - (digitValue b : Int) ≤ 0 := by omega
      have hmul : (acc * 10 - (digitValue b : Int)) * ((10 ^ bs.length : Nat) : Int) ≤
          (acc * 10 - (digitValue b : Int)) * 1 := by
        have hsub : 0 ≤ -(acc * 10 - (digitValue b : Int)) := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hpow hsub
        rw [Int.neg_mul, Int.neg_mul] at hm
        omega
      omega
    · simp only [hlt, ↓reduceIte]
      have hnextMin : longMin ≤ acc * 10 - (digitValue b : Int) := by omega
      have hnext0 : acc * 10 - (digitValue b : Int) ≤ 0 := by omega
      rw [ih (acc * 10 - (digitValue b : Int)) hnextMin hnext0 hbs v, halg]

private theorem parseHexAux_iff (ds : List UInt8) (acc : Int)
    (hacc0 : 0 ≤ acc) (haccMax : acc ≤ longMax)
    (hds : ∀ b ∈ ds, isXdigitByte b = true) :
    ∀ v, parseHexAux acc ds = some v ↔
      v = acc * ((16 ^ ds.length : Nat) : Int) + (evalHex ds : Int) ∧ v ≤ longMax := by
  induction ds generalizing acc with
  | nil =>
    intro v
    simp [parseHexAux, evalHex]
    omega
  | cons b bs ih =>
    intro v
    have hb : isXdigitByte b = true := hds b (by simp)
    have hbs : ∀ x ∈ bs, isXdigitByte x = true := fun x hx => hds x (by simp [hx])
    have hpow : (1 : Int) ≤ ((16 ^ bs.length : Nat) : Int) := by
      have hp := pow_pos_nat 16 bs.length (by decide)
      omega
    have heval : (0 : Int) ≤ (evalHex bs : Int) := Int.natCast_nonneg _
    have hlen : ((16 ^ (b :: bs).length : Nat) : Int) = 16 * ((16 ^ bs.length : Nat) : Int) := by
      simp [List.length_cons, Nat.pow_succ]
      omega
    have halg :
        (acc * 16 + (hexValue b : Int)) * ((16 ^ bs.length : Nat) : Int) + (evalHex bs : Int) =
        acc * ((16 ^ (b :: bs).length : Nat) : Int) + (evalHex (b :: bs) : Int) := by
      rw [hlen, Int.add_mul, Int.mul_assoc]
      simp [evalHex]
      omega
    simp only [parseHexAux]
    by_cases hgt : acc * 16 + (hexValue b : Int) > longMax
    · simp only [hgt, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro hv
      rw [← halg] at hv
      have hmul : (acc * 16 + (hexValue b : Int)) * ((16 ^ bs.length : Nat) : Int) ≥
          (acc * 16 + (hexValue b : Int)) * 1 := by
        exact Int.mul_le_mul_of_nonneg_left hpow (by omega)
      omega
    · simp only [hgt, ↓reduceIte]
      have hnext0 : 0 ≤ acc * 16 + (hexValue b : Int) := by omega
      have hnextMax : acc * 16 + (hexValue b : Int) ≤ longMax := by omega
      rw [ih (acc * 16 + (hexValue b : Int)) hnext0 hnextMax hbs v, halg]

private theorem parseDecPos_0_iff (ds : List UInt8) (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ∀ v, parseDecPosAux 0 ds = some v ↔ v = (evalDecimal ds : Int) ∧ v ≤ longMax := by
  intro v
  have h := parseDecPosAux_iff ds 0 (by omega) (by decide) hds v
  simpa using h

private theorem parseDecNeg_0_iff (ds : List UInt8) (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ∀ v, parseDecNegAux 0 ds = some v ↔ v = -(evalDecimal ds : Int) ∧ longMin ≤ v := by
  intro v
  have h := parseDecNegAux_iff ds 0 (by decide) (by omega) hds v
  simpa using h

private theorem parseHex_0_iff (ds : List UInt8) (hds : ∀ b ∈ ds, isXdigitByte b = true) :
    ∀ v, parseHexAux 0 ds = some v ↔ v = (evalHex ds : Int) ∧ v ≤ longMax := by
  intro v
  have h := parseHexAux_iff ds 0 (by omega) (by decide) hds v
  simpa using h

-- ============================================================================
-- 5. Theorems: `readWholeNumber`
-- ============================================================================

private theorem digit_not_plus (b : UInt8) (hb : isDigitByte b = true) : b ≠ 43 := by
  intro h; subst h; simp [isDigitByte] at hb

private theorem digit_not_minus (b : UInt8) (hb : isDigitByte b = true) : b ≠ 45 := by
  intro h; subst h; simp [isDigitByte] at hb

private theorem validWhole_cases_elim {b : UInt8} {rest : List UInt8} :
    ValidWholeNumberSyntax (b :: rest) →
    (b = 43 ∧ rest ≠ [] ∧ ∀ x ∈ rest, isDigitByte x = true) ∨
    (b = 45 ∧ rest ≠ [] ∧ ∀ x ∈ rest, isDigitByte x = true) ∨
    (b ≠ 43 ∧ b ≠ 45 ∧ ∀ x ∈ b :: rest, isDigitByte x = true) := by
  intro h
  rcases h with ⟨_, hd⟩ | ⟨d, hd1, hd2, hd3⟩ | ⟨d, hd1, hd2, hd3⟩
  · have hb : isDigitByte b = true := hd b (by simp)
    exact Or.inr (Or.inr ⟨digit_not_plus b hb, digit_not_minus b hb, hd⟩)
  · injection hd1 with h1 h2
    subst h1; subst h2
    exact Or.inl ⟨rfl, hd2, hd3⟩
  · injection hd1 with h1 h2
    subst h1; subst h2
    exact Or.inr (Or.inl ⟨rfl, hd2, hd3⟩)

theorem readWholeNumber_spec (bytes : List UInt8) :
    WholeNumberSpec bytes (readWholeNumber bytes) := by
  intro v
  cases bytes with
  | nil =>
    simp [readWholeNumber, ValidWholeNumberSyntax]
  | cons b rest =>
    by_cases hplus : b = 43
    · subst hplus
      dsimp only [readWholeNumber]
      have hmin43 : isMinusByte 43 = false := rfl
      have hplus43 : isPlusByte 43 = true := rfl
      rw [hmin43, hplus43]
      simp only [Bool.or_false, ↓reduceIte]
      by_cases hrest : rest = []
      · subst hrest
        simp only [List.isEmpty_nil, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hvalid, _⟩
        rcases validWhole_cases_elim hvalid with ⟨_, hne, _⟩ | ⟨h45, _⟩ | ⟨h43, _⟩
        · exact hne rfl
        · exact absurd h45 (by decide)
        · exact h43 rfl
      · have hne : rest.isEmpty = false := by simp [hrest]
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hall : rest.all isDigitByte = true
        · rw [hall]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hd : ∀ x ∈ rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
          rw [parseDecPos_0_iff rest hd v]
          constructor
          · rintro ⟨rfl, hle⟩
            refine ⟨Or.inr (Or.inl ⟨rest, rfl, hrest, hd⟩), ?_, ?_⟩
            · simp [wholeNumberMathValue]
            · refine ⟨?_, hle⟩
              have hnn : (0 : Int) ≤ (evalDecimal rest : Int) := Int.natCast_nonneg _
              have hmin : longMin ≤ 0 := by decide
              omega
          · rintro ⟨hvalid, hval, _, hle⟩
            simp [wholeNumberMathValue] at hval
            exact ⟨hval, hle⟩
        · have hnot : ¬ ∀ x ∈ rest, isDigitByte x = true := by
            intro hc
            apply hall
            simpa [List.all_eq_true] using hc
          have hfalse : rest.all isDigitByte = false := by
            cases h : rest.all isDigitByte <;> simp_all
          rw [hfalse]
          simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨hvalid, _⟩
          rcases validWhole_cases_elim hvalid with ⟨_, _, hd⟩ | ⟨hneg, _⟩ | ⟨hne43, _⟩
          · exact hnot hd
          · exact absurd hneg (by decide)
          · exact hne43 rfl
    · by_cases hminus : b = 45
      · subst hminus
        dsimp only [readWholeNumber]
        have hmin45 : isMinusByte 45 = true := rfl
        have hplus45 : isPlusByte 45 = false := rfl
        rw [hmin45, hplus45]
        simp only [Bool.or_true, ↓reduceIte]
        by_cases hrest : rest = []
        · subst hrest
          simp only [List.isEmpty_nil, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨hvalid, _⟩
          rcases validWhole_cases_elim hvalid with ⟨hp, _⟩ | ⟨_, hne, _⟩ | ⟨_, h45, _⟩
          · exact absurd hp (by decide)
          · exact hne rfl
          · exact h45 rfl
        · have hne : rest.isEmpty = false := by simp [hrest]
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hall : rest.all isDigitByte = true
          · rw [hall]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hd : ∀ x ∈ rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
            rw [parseDecNeg_0_iff rest hd v]
            constructor
            · rintro ⟨rfl, hge⟩
              refine ⟨Or.inr (Or.inr ⟨rest, rfl, hrest, hd⟩), ?_, ?_⟩
              · simp [wholeNumberMathValue]
              · refine ⟨hge, ?_⟩
                have hnn : (0 : Int) ≤ (evalDecimal rest : Int) := Int.natCast_nonneg _
                have hmax : (0 : Int) ≤ longMax := by decide
                omega
            · rintro ⟨hvalid, hval, hge, _⟩
              simp [wholeNumberMathValue] at hval
              exact ⟨hval, hge⟩
          · have hnot : ¬ ∀ x ∈ rest, isDigitByte x = true := by
              intro hc
              apply hall
              simpa [List.all_eq_true] using hc
            have hfalse : rest.all isDigitByte = false := by
              cases h : rest.all isDigitByte <;> simp_all
            rw [hfalse]
            simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨hvalid, _⟩
            rcases validWhole_cases_elim hvalid with ⟨hp, _⟩ | ⟨_, _, hd⟩ | ⟨_, hne45, _⟩
            · exact absurd hp (by decide)
            · exact hnot hd
            · exact hne45 rfl
      · have hb43 : isPlusByte b = false := by simp [isPlusByte, hplus]
        have hb45 : isMinusByte b = false := by simp [isMinusByte, hminus]
        simp only [readWholeNumber, hb43, hb45, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          List.isEmpty_cons]
        by_cases hall : (b :: rest).all isDigitByte = true
        · simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hd : ∀ x ∈ b :: rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
          rw [parseDecPos_0_iff (b :: rest) hd v]
          constructor
          · rintro ⟨rfl, hle⟩
            refine ⟨Or.inl ⟨List.cons_ne_nil b rest, hd⟩, ?_, ?_⟩
            · simp [wholeNumberMathValue, hplus, hminus]
            · refine ⟨?_, hle⟩
              have hnn : (0 : Int) ≤ (evalDecimal (b :: rest) : Int) := Int.natCast_nonneg _
              have hmin : longMin ≤ 0 := by decide
              omega
          · rintro ⟨hvalid, hval, _, hle⟩
            simp [wholeNumberMathValue, hplus, hminus] at hval
            exact ⟨hval, hle⟩
        · have hnot : ¬ ∀ x ∈ b :: rest, isDigitByte x = true := by
            intro hc
            apply hall
            simpa [List.all_eq_true] using hc
          simp only [hall, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨hvalid, _⟩
          rcases validWhole_cases_elim hvalid with ⟨hp, _⟩ | ⟨hm, _⟩ | ⟨_, _, hd⟩
          · exact hplus hp
          · exact hminus hm
          · exact hnot hd

theorem readWholeNumber_bounds {bytes : List UInt8} {v : Int}
    (h : readWholeNumber bytes = some v) : isLongRange v := by
  have hs := (readWholeNumber_spec bytes v).mp h
  exact hs.2.2

theorem readWholeNumber_rejects_malformed (bytes : List UInt8)
    (h : bytes = [] ∨ bytes = [43] ∨ bytes = [45] ∨
      (∃ b ∈ bytes, b = 32 ∨ b = 9 ∨ b = 120 ∨ b = 88 ∨ b = 0)) :
    readWholeNumber bytes = none := by
  cases hnone : readWholeNumber bytes with
  | none => rfl
  | some v =>
    exfalso
    have hv := (readWholeNumber_spec bytes v).mp hnone |>.1
    rcases h with rfl | rfl | rfl | ⟨x, hx, hbad⟩
    · rcases hv with ⟨hne, _⟩ | ⟨d, hd, _⟩ | ⟨d, hd, _⟩
      · exact hne rfl
      · cases hd
      · cases hd
    · rcases hv with ⟨_, hd⟩ | ⟨d, hd1, hd2, _⟩ | ⟨d, hd1, _⟩
      · have hdig := hd 43 (by simp)
        simp [isDigitByte] at hdig
      · injection hd1 with _ h2
        exact hd2 h2.symm
      · injection hd1 with h1 _
        exact absurd h1 (by decide)
    · rcases hv with ⟨_, hd⟩ | ⟨d, hd1, _⟩ | ⟨d, hd1, hd2, _⟩
      · have hdig := hd 45 (by simp)
        simp [isDigitByte] at hdig
      · injection hd1 with h1 _
        exact absurd h1 (by decide)
      · injection hd1 with _ h2
        exact hd2 h2.symm
    · have hdig : isDigitByte x = true := by
        rcases hv with ⟨_, hd⟩ | ⟨d, hd1, _, hd3⟩ | ⟨d, hd1, _, hd3⟩
        · exact hd x hx
        · rw [hd1] at hx
          cases hx with
          | head =>
            exfalso
            rcases hbad with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
          | tail _ hxd => exact hd3 x hxd
        · rw [hd1] at hx
          cases hx with
          | head =>
            exfalso
            rcases hbad with h' | h' | h' | h' | h' <;> exact absurd h' (by decide)
          | tail _ hxd => exact hd3 x hxd
      rcases hbad with rfl | rfl | rfl | rfl | rfl <;> simp [isDigitByte] at hdig

def CanonicalWholeBytes (bytes : List UInt8) : Prop :=
  bytes = [48] ∨
  (∃ d ds, bytes = d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true) ∨
  (∃ d ds, bytes = 45 :: d :: ds ∧ isDigitByte d = true ∧ d ≠ 48 ∧ ∀ x ∈ ds, isDigitByte x = true)

private theorem evalDecimal_pos_of_nonzero_head {d : UInt8} {ds : List UInt8}
    (hd : isDigitByte d = true) (hne : d ≠ 48) :
    0 < evalDecimal (d :: ds) := by
  simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd
  have hneNat : d.toNat ≠ 48 := fun h => hne (UInt8.toNat_inj.mp h)
  have hdv : 0 < digitValue d := by
    simp only [digitValue]
    omega
  have hp := pow_pos_nat 10 ds.length (by decide)
  simp only [evalDecimal]
  have hmul : 0 < digitValue d * 10 ^ ds.length := Nat.mul_pos hdv hp
  omega

private theorem evalDecimal_lt_pow {ds : List UInt8} (hds : ∀ x ∈ ds, isDigitByte x = true) :
    evalDecimal ds < 10 ^ ds.length := by
  induction ds with
  | nil => simp [evalDecimal]
  | cons b bs ih =>
    have hb := hds b (by simp)
    have hdv : digitValue b ≤ 9 := digitValue_le_nine hb
    have hbs := ih (fun x hx => hds x (by simp [hx]))
    simp only [evalDecimal, List.length_cons, Nat.pow_succ]
    have hmul : digitValue b * 10 ^ bs.length ≤ 9 * 10 ^ bs.length :=
      Nat.mul_le_mul_right _ hdv
    omega

private theorem evalDecimal_injective_eq_len {a b : List UInt8}
    (ha : ∀ x ∈ a, isDigitByte x = true)
    (hb : ∀ x ∈ b, isDigitByte x = true)
    (hlen : a.length = b.length)
    (heq : evalDecimal a = evalDecimal b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen
      have hlenxy : xs.length = ys.length := by omega
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      have hxs : ∀ z ∈ xs, isDigitByte z = true := fun z hz => ha z (by simp [hz])
      have hys : ∀ z ∈ ys, isDigitByte z = true := fun z hz => hb z (by simp [hz])
      have hlt_x := evalDecimal_lt_pow hxs
      have hlt_y := evalDecimal_lt_pow hys
      rw [hlenxy] at hlt_x
      simp only [evalDecimal, hlenxy] at heq
      have hxy_dv : digitValue x = digitValue y := by
        by_cases hxyeq : digitValue x = digitValue y
        · exact hxyeq
        · exfalso
          cases Nat.lt_or_gt_of_ne hxyeq with
          | inl hlt =>
            have hstep : (digitValue x + 1) * 10 ^ ys.length ≤ digitValue y * 10 ^ ys.length :=
              Nat.mul_le_mul_right _ hlt
            rw [Nat.add_mul, Nat.one_mul] at hstep
            omega
          | inr hgt =>
            have hstep : (digitValue y + 1) * 10 ^ ys.length ≤ digitValue x * 10 ^ ys.length :=
              Nat.mul_le_mul_right _ hgt
            rw [Nat.add_mul, Nat.one_mul] at hstep
            omega
      have hxy : x = y := by
        simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hx hy
        simp only [digitValue] at hxy_dv
        exact UInt8.toNat_inj.mp (by omega)
      subst hxy
      have htail : evalDecimal xs = evalDecimal ys := by omega
      rw [ih hxs hys hlenxy htail]

private theorem evalDecimal_injective_same_nz {a b : List UInt8}
    (ha : ∀ x ∈ a, isDigitByte x = true)
    (hb : ∀ x ∈ b, isDigitByte x = true)
    (hanz : match a with | [] => True | d :: _ => d ≠ 48)
    (hbnz : match b with | [] => True | d :: _ => d ≠ 48)
    (heq : evalDecimal a = evalDecimal b) : a = b := by
  cases a with
  | nil =>
    cases b with
    | nil => rfl
    | cons d ds =>
      have hd := hb d (by simp)
      have hpos := evalDecimal_pos_of_nonzero_head hd hbnz (ds := ds)
      have heq' : 0 = evalDecimal (d :: ds) := heq
      omega
  | cons d1 ds1 =>
    cases b with
    | nil =>
      have hd := ha d1 (by simp)
      have hpos := evalDecimal_pos_of_nonzero_head hd hanz (ds := ds1)
      have heq' : evalDecimal (d1 :: ds1) = 0 := heq
      omega
    | cons d2 ds2 =>
      have hd1 := ha d1 (by simp)
      have hd2 := hb d2 (by simp)
      have hlen : (d1 :: ds1).length = (d2 :: ds2).length := by
        by_cases hlenEq : (d1 :: ds1).length = (d2 :: ds2).length
        · exact hlenEq
        · exfalso
          cases Nat.lt_or_gt_of_ne hlenEq with
          | inl hlt =>
            have h1lt : evalDecimal (d1 :: ds1) < 10 ^ (d1 :: ds1).length :=
              evalDecimal_lt_pow ha
            have hpowle : 10 ^ (d1 :: ds1).length ≤ 10 ^ ds2.length :=
              Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hlt ⊢; omega)
            have h2ge : 10 ^ ds2.length ≤ evalDecimal (d2 :: ds2) := by
              have hneNat : d2.toNat ≠ 48 := fun h => hbnz (UInt8.toNat_inj.mp h)
              have hdv2 : 1 ≤ digitValue d2 := by
                simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd2
                simp only [digitValue]
                omega
              simp only [evalDecimal]
              have hm := Nat.mul_le_mul_right (10 ^ ds2.length) hdv2
              simp only [Nat.one_mul] at hm
              omega
            have hcontra : evalDecimal (d1 :: ds1) < evalDecimal (d2 :: ds2) :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1lt hpowle) h2ge
            exact absurd heq (Nat.ne_of_lt hcontra)
          | inr hgt =>
            have h2lt : evalDecimal (d2 :: ds2) < 10 ^ (d2 :: ds2).length :=
              evalDecimal_lt_pow hb
            have hpowle : 10 ^ (d2 :: ds2).length ≤ 10 ^ ds1.length :=
              Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at hgt ⊢; omega)
            have h1ge : 10 ^ ds1.length ≤ evalDecimal (d1 :: ds1) := by
              have hneNat : d1.toNat ≠ 48 := fun h => hanz (UInt8.toNat_inj.mp h)
              have hdv1 : 1 ≤ digitValue d1 := by
                simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd1
                simp only [digitValue]
                omega
              simp only [evalDecimal]
              have hm := Nat.mul_le_mul_right (10 ^ ds1.length) hdv1
              simp only [Nat.one_mul] at hm
              omega
            have hcontra : evalDecimal (d2 :: ds2) < evalDecimal (d1 :: ds1) :=
              Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2lt hpowle) h1ge
            exact absurd heq.symm (Nat.ne_of_lt hcontra)
      exact evalDecimal_injective_eq_len ha hb hlen heq

private theorem wholeMath_of_not_sign {b : UInt8} {rest : List UInt8}
    (h43 : b ≠ 43) (h45 : b ≠ 45) :
    wholeNumberMathValue (b :: rest) = (evalDecimal (b :: rest) : Int) := by
  simp [wholeNumberMathValue, h43, h45]

theorem readWholeNumber_canonical_injective {a b : List UInt8} {v : Int}
    (ha : CanonicalWholeBytes a) (hb : CanonicalWholeBytes b)
    (hra : readWholeNumber a = some v) (hrb : readWholeNumber b = some v) :
    a = b := by
  have hsa := (readWholeNumber_spec a v).mp hra
  have hsb := (readWholeNumber_spec b v).mp hrb
  have hval : wholeNumberMathValue a = wholeNumberMathValue b := by omega
  rcases ha with rfl | ⟨da, dsa, rfl, hda1, hda2, hdsa⟩ | ⟨da, dsa, rfl, hda1, hda2, hdsa⟩
  · rcases hb with rfl | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩ | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩
    · rfl
    · exfalso
      rw [wholeMath_of_not_sign (digit_not_plus db hdb1) (digit_not_minus db hdb1)] at hval
      have hval' : (0 : Int) = (evalDecimal (db :: dsb) : Int) := by
        simpa [wholeNumberMathValue, evalDecimal, digitValue] using hval
      have hpos := evalDecimal_pos_of_nonzero_head hdb1 hdb2 (ds := dsb)
      omega
    · exfalso
      have hval' : (0 : Int) = -(evalDecimal (db :: dsb) : Int) := hval
      have hpos := evalDecimal_pos_of_nonzero_head hdb1 hdb2 (ds := dsb)
      omega
  · rcases hb with rfl | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩ | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩
    · exfalso
      rw [wholeMath_of_not_sign (digit_not_plus da hda1) (digit_not_minus da hda1)] at hval
      have hpos := evalDecimal_pos_of_nonzero_head hda1 hda2 (ds := dsa)
      have hval' : (evalDecimal (da :: dsa) : Int) = 0 := by
        simpa [wholeNumberMathValue, evalDecimal, digitValue] using hval
      omega
    · have ha_all : ∀ x ∈ da :: dsa, isDigitByte x = true := by
        intro x hx; cases hx with | head => exact hda1 | tail _ hx => exact hdsa x hx
      have hb_all : ∀ x ∈ db :: dsb, isDigitByte x = true := by
        intro x hx; cases hx with | head => exact hdb1 | tail _ hx => exact hdsb x hx
      rw [wholeMath_of_not_sign (digit_not_plus da hda1) (digit_not_minus da hda1),
          wholeMath_of_not_sign (digit_not_plus db hdb1) (digit_not_minus db hdb1)] at hval
      exact evalDecimal_injective_same_nz ha_all hb_all hda2 hdb2 (by omega)
    · exfalso
      rw [wholeMath_of_not_sign (digit_not_plus da hda1) (digit_not_minus da hda1)] at hval
      simp only [wholeNumberMathValue] at hval
      have hp1 := evalDecimal_pos_of_nonzero_head hda1 hda2 (ds := dsa)
      have hp2 := evalDecimal_pos_of_nonzero_head hdb1 hdb2 (ds := dsb)
      omega
  · rcases hb with rfl | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩ | ⟨db, dsb, rfl, hdb1, hdb2, hdsb⟩
    · exfalso
      have hval' : -(evalDecimal (da :: dsa) : Int) = 0 := by
        simpa [wholeNumberMathValue, evalDecimal, digitValue] using hval
      have hp := evalDecimal_pos_of_nonzero_head hda1 hda2 (ds := dsa)
      omega
    · exfalso
      rw [wholeMath_of_not_sign (digit_not_plus db hdb1) (digit_not_minus db hdb1)] at hval
      simp only [wholeNumberMathValue] at hval
      have hp1 := evalDecimal_pos_of_nonzero_head hda1 hda2 (ds := dsa)
      have hp2 := evalDecimal_pos_of_nonzero_head hdb1 hdb2 (ds := dsb)
      omega
    · have ha_all : ∀ x ∈ da :: dsa, isDigitByte x = true := by
        intro x hx; cases hx with | head => exact hda1 | tail _ hx => exact hdsa x hx
      have hb_all : ∀ x ∈ db :: dsb, isDigitByte x = true := by
        intro x hx; cases hx with | head => exact hdb1 | tail _ hx => exact hdsb x hx
      simp [wholeNumberMathValue] at hval
      have heq := evalDecimal_injective_same_nz ha_all hb_all hda2 hdb2 (by omega)
      rw [heq]

-- ============================================================================
-- 6. Theorems: `parseContentLength`
-- ============================================================================

theorem parseContentLength_spec (bytes : List UInt8) :
    ContentLengthSpec bytes (parseContentLength bytes) := by
  intro v
  by_cases hempty : bytes = []
  · subst hempty
    simp [parseContentLength, ValidContentLengthSyntax]
  · have hne : bytes.isEmpty = false := by simp [hempty]
    by_cases hall : bytes.all isDigitByte = true
    · have hd : ∀ x ∈ bytes, isDigitByte x = true := by simpa [List.all_eq_true] using hall
      simp only [parseContentLength, hne, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_true]
      rw [parseDecPos_0_iff bytes hd v]
      constructor
      · rintro ⟨rfl, hle⟩
        exact ⟨⟨hempty, hd⟩, rfl, Int.natCast_nonneg _, hle⟩
      · rintro ⟨_, hv, _, hle⟩
        exact ⟨hv, hle⟩
    · have hnot : ¬ ∀ x ∈ bytes, isDigitByte x = true := by
        intro hc
        apply hall
        simpa [List.all_eq_true] using hc
      simp only [parseContentLength, hne, Bool.false_eq_true, ↓reduceIte, hall, Bool.not_false,
        reduceCtorEq, false_iff]
      rintro ⟨⟨_, hd⟩, _⟩
      exact hnot hd

theorem parseContentLength_nonneg_and_bounded {bytes : List UInt8} {v : Int}
    (h : parseContentLength bytes = some v) : 0 ≤ v ∧ v ≤ longMax := by
  have hs := (parseContentLength_spec bytes v).mp h
  exact hs.2.2

theorem parseContentLength_rejects_smuggling_chars (bytes : List UInt8)
    (h : bytes = [] ∨ ∃ b ∈ bytes, b = 43 ∨ b = 45 ∨ b = 32 ∨ b = 9 ∨ b = 44 ∨ b = 120 ∨ b = 59) :
    parseContentLength bytes = none := by
  cases hcur : parseContentLength bytes with
  | none => rfl
  | some v =>
    exfalso
    have hs := (parseContentLength_spec bytes v).mp hcur |>.1
    rcases h with rfl | ⟨b, hb, hbad⟩
    · exact hs.1 rfl
    · have hdig := hs.2 b hb
      rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [isDigitByte] at hdig

theorem parseContentLength_subsumed_by_readWholeNumber {bytes : List UInt8} {v : Int}
    (h : parseContentLength bytes = some v) :
    readWholeNumber bytes = some v ∧ 0 ≤ v := by
  have hs := (parseContentLength_spec bytes v).mp h
  have hvalid : ValidWholeNumberSyntax bytes := Or.inl hs.1
  have hnn : 0 ≤ v := hs.2.2.1
  have hle : v ≤ longMax := hs.2.2.2
  have hmin : longMin ≤ 0 := by decide
  have hlong : isLongRange v := ⟨by omega, hle⟩
  have hmath : v = wholeNumberMathValue bytes := by
    cases bytes with
    | nil => exact absurd rfl hs.1.1
    | cons b rest =>
      have hb := hs.1.2 b (by simp)
      have hnp := digit_not_plus b hb
      have hnm := digit_not_minus b hb
      simp [wholeNumberMathValue, hnp, hnm]
      exact hs.2.1
  exact ⟨(readWholeNumber_spec bytes v).mpr ⟨hvalid, hmath, hlong⟩, hnn⟩

-- ============================================================================
-- 7. Theorems: `parseChunkSize`
-- ============================================================================

private theorem splitAtSemicolon_sound (bytes : List UInt8) :
    let (hex, ext) := splitAtSemicolon bytes
    ChunkLineDecomposition bytes hex ext := by
  induction bytes with
  | nil =>
    simp [splitAtSemicolon, ChunkLineDecomposition]
  | cons b bs ih =>
    by_cases hsemi : b = 59
    · subst hsemi
      simp [splitAtSemicolon, isSemicolonByte, ChunkLineDecomposition]
    · have hfb : isSemicolonByte b = false := by simp [isSemicolonByte, hsemi]
      simp only [splitAtSemicolon, hfb, Bool.false_eq_true, ↓reduceIte]
      rcases ih with ⟨hcat, hno, hext⟩
      refine ⟨?_, ?_, hext⟩
      · conv => lhs; rw [hcat]
        rfl
      · intro x hx
        cases hx with
        | head => exact hsemi
        | tail _ hxs => exact hno x hxs

private theorem chunkLineDecomposition_unique {bytes hex1 ext1 hex2 ext2 : List UInt8}
    (h1 : ChunkLineDecomposition bytes hex1 ext1)
    (h2 : ChunkLineDecomposition bytes hex2 ext2) :
    hex1 = hex2 ∧ ext1 = ext2 := by
  rcases h1 with ⟨hc1, hn1, he1⟩
  rcases h2 with ⟨hc2, hn2, he2⟩
  have hcat : hex1 ++ ext1 = hex2 ++ ext2 := hc1.symm.trans hc2
  clear hc1 hc2
  induction hex1 generalizing hex2 with
  | nil =>
    cases hex2 with
    | nil => simp at hcat; exact ⟨rfl, hcat⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append] at hcat
      rcases he1 with rfl | ⟨rest, rfl⟩
      · exact absurd hcat (by simp)
      · have hy := hn2 y (by simp)
        injection hcat with hy_eq _
        exact absurd hy_eq.symm hy
  | cons x xs ih =>
    cases hex2 with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hcat
      rcases he2 with rfl | ⟨rest, rfl⟩
      · exact absurd hcat (by simp)
      · have hx := hn1 x (by simp)
        injection hcat with hx_eq _
        exact absurd hx_eq hx
    | cons y ys =>
      simp only [List.cons_append] at hcat
      injection hcat with hxy hrest
      subst hxy
      have hn1' : ∀ b ∈ xs, b ≠ 59 := fun b hb => hn1 b (by simp [hb])
      have hn2' : ∀ b ∈ ys, b ≠ 59 := fun b hb => hn2 b (by simp [hb])
      have hres := ih hn1' hn2' hrest
      exact ⟨congrArg (List.cons x) hres.1, hres.2⟩

private theorem div16_sanity_iff {n : Int} (hn : 0 ≤ n) :
    n / 16 ≤ chunkSizeSanityBound ↔ n ≤ chunkSizeMaxAccepted := by
  simp only [chunkSizeSanityBound, chunkSizeMaxAccepted]
  omega

theorem parseChunkSize_spec (bytes : List UInt8) :
    ChunkSizeSpec bytes (parseChunkSize bytes) := by
  intro v
  have hdecomp := splitAtSemicolon_sound bytes
  rcases hpair : splitAtSemicolon bytes with ⟨hex, ext⟩
  rw [hpair] at hdecomp
  simp only [parseChunkSize, hpair]
  by_cases hempty : hex = []
  · subst hempty
    simp only [List.isEmpty_nil, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hex', ext', hdec', hvalid', _⟩
    have hu := (chunkLineDecomposition_unique hdecomp hdec').1
    exact hvalid'.1 hu.symm
  · have hne : hex.isEmpty = false := by simp [hempty]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hall : hex.all isXdigitByte = true
    · have hxd : ∀ b ∈ hex, isXdigitByte b = true := by simpa [List.all_eq_true] using hall
      simp only [hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hhex : parseHexAux 0 hex with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hex', ext', hdec', _, _, hv, _, hmax⟩
        have hu := (chunkLineDecomposition_unique hdecomp hdec').1
        subst hu
        have hle_long : v ≤ longMax := by
          have hc : chunkSizeMaxAccepted ≤ longMax := by decide
          omega
        have hsome := (parseHex_0_iff hex hxd v).mpr ⟨hv, hle_long⟩
        rw [hhex] at hsome
        cases hsome
      | some parsedSize =>
        have hp_spec := (parseHex_0_iff hex hxd parsedSize).mp hhex
        have hp_nn : 0 ≤ parsedSize := by
          rw [hp_spec.1]
          exact Int.natCast_nonneg _
        by_cases hbound : parsedSize / 16 > chunkSizeSanityBound
        · simp only [hbound, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨hex', ext', hdec', _, _, hv, _, hmax⟩
          have hu := (chunkLineDecomposition_unique hdecomp hdec').1
          subst hu
          have hdiv := (div16_sanity_iff hp_nn).mpr (by omega)
          omega
        · simp only [hbound, ↓reduceIte]
          by_cases hext : ext.any (fun b => !isTabByte b && isCntrlByte b) = true
          · simp only [hext, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨hex', ext', hdec', _, hsafe', _⟩
            have hu := (chunkLineDecomposition_unique hdecomp hdec').2
            subst hu
            simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', isTabByte] at hext
            rcases hext with ⟨b, hb, hnt, hcnt⟩
            rcases hsafe' b hb with htab | hnc
            · rw [htab] at hnt
              cases hnt
            · rw [hcnt] at hnc
              cases hnc
          · have hsafe : SafeChunkExt ext := by
              intro b hb
              by_cases htab : b = 9
              · exact Or.inl htab
              · right
                cases hc : isCntrlByte b
                · rfl
                · exfalso
                  apply hext
                  simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', isTabByte]
                  exact ⟨b, hb, by simp [htab], hc⟩
            simp only [hext, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro hsome
              injection hsome with hvp
              subst hvp
              refine ⟨hex, ext, hdecomp, ⟨hempty, hxd⟩, hsafe, hp_spec.1, hp_nn, ?_⟩
              exact (div16_sanity_iff hp_nn).mp (by omega)
            · rintro ⟨hex', ext', hdec', _, _, hv, _, _⟩
              have hu := (chunkLineDecomposition_unique hdecomp hdec').1
              subst hu
              rw [← hp_spec.1] at hv
              exact congrArg some hv.symm
    · have hnot : ¬ ∀ b ∈ hex, isXdigitByte b = true := by
        intro hc
        apply hall
        simpa [List.all_eq_true] using hc
      have hfalse : hex.all isXdigitByte = false := by
        cases h : hex.all isXdigitByte <;> simp_all
      rw [hfalse]
      simp only [Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨hex', ext', hdec', hvalid', _⟩
      have hu := (chunkLineDecomposition_unique hdecomp hdec').1
      subst hu
      exact hnot hvalid'.2

theorem parseChunkSize_bounds {bytes : List UInt8} {v : Int}
    (h : parseChunkSize bytes = some v) :
    0 ≤ v ∧ v ≤ chunkSizeMaxAccepted ∧ v ≤ longMax := by
  have hs := (parseChunkSize_spec bytes v).mp h
  rcases hs with ⟨_, _, _, _, _, _, hnn, hmax⟩
  have hlong : chunkSizeMaxAccepted ≤ longMax := by decide
  exact ⟨hnn, hmax, by omega⟩

theorem parseChunkSize_rejects_control_in_extension (hex ext : List UInt8)
    (hb : ∃ b ∈ ext, b ≠ 9 ∧ isCntrlByte b = true)
    (hno : ∀ b ∈ hex, b ≠ 59)
    (hext : ext = [] ∨ ∃ rest, ext = 59 :: rest) :
    parseChunkSize (hex ++ ext) = none := by
  cases hres : parseChunkSize (hex ++ ext) with
  | none => rfl
  | some v =>
    exfalso
    have hs := (parseChunkSize_spec (hex ++ ext) v).mp hres
    rcases hs with ⟨hex', ext', hdec', _, hsafe', _⟩
    have hdec : ChunkLineDecomposition (hex ++ ext) hex ext := ⟨rfl, hno, hext⟩
    have hu := (chunkLineDecomposition_unique hdec hdec').2
    subst hu
    rcases hb with ⟨b, hbin, hnt, hcnt⟩
    rcases hsafe' b hbin with htab | hnc
    · exact hnt htab
    · rw [hcnt] at hnc
      exact Bool.noConfusion hnc

theorem parseChunkSize_extension_invariant {hex ext1 ext2 : List UInt8}
    (hno : ∀ b ∈ hex, b ≠ 59)
    (he1 : ext1 = [] ∨ ∃ r1, ext1 = 59 :: r1)
    (he2 : ext2 = [] ∨ ∃ r2, ext2 = 59 :: r2)
    (hs1 : SafeChunkExt ext1)
    (hs2 : SafeChunkExt ext2) :
    parseChunkSize (hex ++ ext1) = parseChunkSize (hex ++ ext2) := by
  have hdec1 : ChunkLineDecomposition (hex ++ ext1) hex ext1 := ⟨rfl, hno, he1⟩
  have hdec2 : ChunkLineDecomposition (hex ++ ext2) hex ext2 := ⟨rfl, hno, he2⟩
  cases h1 : parseChunkSize (hex ++ ext1) with
  | none =>
    cases h2 : parseChunkSize (hex ++ ext2) with
    | none => rfl
    | some v =>
      exfalso
      have hs := (parseChunkSize_spec (hex ++ ext2) v).mp h2
      rcases hs with ⟨hex', ext', hdec', hv', _, hval, hnn, hmax⟩
      have hu := chunkLineDecomposition_unique hdec2 hdec'
      cases hu with | intro hu1 hu2 =>
      subst hu1; subst hu2
      have hsome := (parseChunkSize_spec (hex ++ ext1) v).mpr
        ⟨hex, ext1, hdec1, hv', hs1, hval, hnn, hmax⟩
      rw [h1] at hsome
      cases hsome
  | some v =>
    have hs := (parseChunkSize_spec (hex ++ ext1) v).mp h1
    rcases hs with ⟨hex', ext', hdec', hv', _, hval, hnn, hmax⟩
    have hu := chunkLineDecomposition_unique hdec1 hdec'
    cases hu with | intro hu1 hu2 =>
    subst hu1; subst hu2
    exact ((parseChunkSize_spec (hex ++ ext2) v).mpr
      ⟨hex, ext2, hdec2, hv', hs2, hval, hnn, hmax⟩).symm

theorem parseChunkSize_ceiling_threshold :
    parseChunkSize [49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 102] = some chunkSizeMaxAccepted ∧
    parseChunkSize [49, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 49, 48] = none := by
  decide

-- ============================================================================
-- 8. Theorems: `parseQueryInteger` and Rejection Texts
-- ============================================================================

private theorem wholeMath_nonneg_of_not_minus {b : UInt8} {rest : List UInt8}
    (hne : b ≠ 45) : 0 ≤ wholeNumberMathValue (b :: rest) := by
  by_cases hp : b = 43
  · subst hp
    simp [wholeNumberMathValue]
  · simp [wholeNumberMathValue, hp, hne]

private theorem wholeMath_nonpos_of_minus {rest : List UInt8} :
    wholeNumberMathValue (45 :: rest) ≤ 0 := by
  simp [wholeNumberMathValue]

private theorem validWhole_ne_nil {bytes : List UInt8} (h : ValidWholeNumberSyntax bytes) :
    bytes ≠ [] := by
  rcases h with ⟨hne, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact hne
  · subst h; exact List.cons_ne_nil _ _
  · subst h; exact List.cons_ne_nil _ _

private theorem queryIntSpec_of_parsed
    {bytes : List UInt8} {minVal maxVal n : Int}
    (hvalid : ValidWholeNumberSyntax bytes)
    (hmath : n = wholeNumberMathValue bytes)
    (hlr : isLongRange n) :
    QueryIntSpec bytes minVal maxVal
      (if n < minVal then .err .tooSmall
       else if n > maxVal then .err .tooLarge
       else .ok n) := by
  have hne : bytes ≠ [] := validWhole_ne_nil hvalid
  have hlr_m : isLongRange (wholeNumberMathValue bytes) := hmath ▸ hlr
  dsimp only [QueryIntSpec]
  by_cases hlt : n < minVal
  · simp only [hlt, ↓reduceIte]
    refine ⟨by simp [hne], by simp [hvalid], ?_, ?_, ?_⟩
    · simp only [true_iff]
      exact ⟨hvalid, Or.inr ⟨hlr_m, by omega⟩⟩
    · simp only [QueryIntOutcome.err.injEq, reduceCtorEq, false_iff]
      rintro ⟨_, hmax | ⟨_, hge, _⟩⟩
      · have := hlr_m.2; omega
      · omega
    · intro v
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hv, _, hge, _⟩
      omega
  · by_cases hgt : n > maxVal
    · simp only [hlt, ↓reduceIte, hgt]
      refine ⟨by simp [hne], by simp [hvalid], ?_, ?_, ?_⟩
      · simp only [QueryIntOutcome.err.injEq, reduceCtorEq, false_iff]
        rintro ⟨_, hmin | ⟨_, hlt'⟩⟩
        · have := hlr_m.1; omega
        · omega
      · simp only [true_iff]
        exact ⟨hvalid, Or.inr ⟨hlr_m, by omega, by omega⟩⟩
      · intro v
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, hv, _, _, hle⟩
        omega
    · simp only [hlt, ↓reduceIte, hgt]
      refine ⟨by simp [hne], by simp [hvalid], ?_, ?_, ?_⟩
      · simp only [reduceCtorEq, false_iff]
        rintro ⟨_, hmin | ⟨_, hlt'⟩⟩
        · have := hlr_m.1; omega
        · omega
      · simp only [reduceCtorEq, false_iff]
        rintro ⟨_, hmax | ⟨_, _, hgt'⟩⟩
        · have := hlr_m.2; omega
        · omega
      · intro v
        simp only [QueryIntOutcome.ok.injEq]
        constructor
        · rintro rfl; exact ⟨hvalid, hmath, hlr, by omega, by omega⟩
        · rintro ⟨_, hv, _⟩; exact hmath.trans hv.symm

private theorem queryIntSpec_of_neg_overflow
    {bytes : List UInt8} {minVal maxVal : Int}
    (hvalid : ValidWholeNumberSyntax bytes)
    (hltMin : wholeNumberMathValue bytes < longMin) :
    QueryIntSpec bytes minVal maxVal (.err .tooSmall) := by
  have hne : bytes ≠ [] := validWhole_ne_nil hvalid
  refine ⟨by simp [hne], by simp [hvalid], ?_, ?_, ?_⟩
  · simp [hvalid, hltMin]
  · simp only [QueryIntOutcome.err.injEq, reduceCtorEq, false_iff]
    rintro ⟨_, hgt | ⟨hlr, _⟩⟩
    · have : longMin ≤ longMax := by decide
      omega
    · have := hlr.1; omega
  · intro v
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, hv, hlr, _⟩
    have := hlr.1
    omega

private theorem queryIntSpec_of_pos_overflow
    {bytes : List UInt8} {minVal maxVal : Int}
    (hvalid : ValidWholeNumberSyntax bytes)
    (hgtMax : wholeNumberMathValue bytes > longMax) :
    QueryIntSpec bytes minVal maxVal (.err .tooLarge) := by
  have hne : bytes ≠ [] := validWhole_ne_nil hvalid
  refine ⟨by simp [hne], by simp [hvalid], ?_, ?_, ?_⟩
  · simp only [QueryIntOutcome.err.injEq, reduceCtorEq, false_iff]
    rintro ⟨_, hlt | ⟨hlr, _⟩⟩
    · have : longMin ≤ longMax := by decide
      omega
    · have := hlr.2; omega
  · simp [hvalid, hgtMax]
  · intro v
    simp only [reduceCtorEq, false_iff]
    rintro ⟨_, hv, hlr, _⟩
    have := hlr.2
    omega

theorem parseQueryInteger_spec (bytes : List UInt8) (minVal maxVal : Int) :
    QueryIntSpec bytes minVal maxVal (parseQueryInteger bytes minVal maxVal) := by
  cases bytes with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [parseQueryInteger]
    · simp [parseQueryInteger]
    · simp [parseQueryInteger, ValidWholeNumberSyntax]
    · simp [parseQueryInteger, ValidWholeNumberSyntax]
    · intro v
      simp [parseQueryInteger, ValidWholeNumberSyntax]
  | cons b rest =>
    by_cases hminus : b = 45
    · subst hminus
      have hminb : isMinusByte 45 = true := rfl
      have hplusb : isPlusByte 45 = false := rfl
      by_cases hrest : rest = []
      · subst hrest
        have hinvalid : ¬ ValidWholeNumberSyntax [45] := by
          intro hv
          rcases validWhole_cases_elim hv with ⟨hp, _⟩ | ⟨_, hne, _⟩ | ⟨_, hm, _⟩
          · exact absurd hp (by decide)
          · exact hne rfl
          · exact hm rfl
        have hpq : parseQueryInteger [45] minVal maxVal = .err .invalidDigit := by
          dsimp only [parseQueryInteger]
          rw [hminb, hplusb]
          rfl
        rw [hpq]
        refine ⟨by simp, by simp [hinvalid], by simp [hinvalid], by simp [hinvalid], fun v => by simp [hinvalid]⟩
      · have hne : rest.isEmpty = false := by simp [hrest]
        by_cases hall : rest.all isDigitByte = true
        · have hd : ∀ x ∈ rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
          have hvalid : ValidWholeNumberSyntax (45 :: rest) :=
            Or.inr (Or.inr ⟨rest, rfl, hrest, hd⟩)
          have hmath : wholeNumberMathValue (45 :: rest) = -(evalDecimal rest : Int) := rfl
          have hleMax : -(evalDecimal rest : Int) ≤ longMax := by
            have hnn : (0 : Int) ≤ (evalDecimal rest : Int) := Int.natCast_nonneg _
            have hm : (0 : Int) ≤ longMax := by decide
            omega
          have hpq_eq : parseQueryInteger (45 :: rest) minVal maxVal =
              match parseDecNegAux 0 rest with
              | none => .err .tooSmall
              | some n => if n < minVal then .err .tooSmall else if n > maxVal then .err .tooLarge else .ok n := by
            simp only [parseQueryInteger, hminb, hplusb, Bool.or_true, ↓reduceIte, hne, hall,
              Bool.not_true, Bool.or_self, Bool.false_eq_true]
          rw [hpq_eq]
          cases hp : parseDecNegAux 0 rest with
          | none =>
            have hltMin : -(evalDecimal rest : Int) < longMin := by
              by_cases hge : -(evalDecimal rest : Int) ≥ longMin
              · exfalso
                have hsome := (parseDecNeg_0_iff rest hd (-(evalDecimal rest : Int))).mpr ⟨rfl, by omega⟩
                rw [hp] at hsome
                cases hsome
              · omega
            rw [← hmath] at hltMin
            exact queryIntSpec_of_neg_overflow hvalid hltMin
          | some n =>
            have hnspec := (parseDecNeg_0_iff rest hd n).mp hp
            have hlr : isLongRange n := ⟨hnspec.2, by omega⟩
            rw [← hmath] at hnspec
            exact queryIntSpec_of_parsed hvalid hnspec.1 hlr
        · have hnot : ¬ ∀ x ∈ rest, isDigitByte x = true := by
            intro hc; apply hall; simpa [List.all_eq_true] using hc
          have hinvalid : ¬ ValidWholeNumberSyntax (45 :: rest) := by
            intro hv
            rcases validWhole_cases_elim hv with ⟨hp, _⟩ | ⟨_, _, hd⟩ | ⟨_, hm, _⟩
            · exact absurd hp (by decide)
            · exact hnot hd
            · exact hm rfl
          have hfalse : rest.all isDigitByte = false := by
            cases h : rest.all isDigitByte <;> simp_all
          have hpq : parseQueryInteger (45 :: rest) minVal maxVal = .err .invalidDigit := by
            simp only [parseQueryInteger, hminb, hplusb, Bool.or_true, ↓reduceIte, hne, hfalse,
              Bool.not_false, Bool.or_true]
          rw [hpq]
          refine ⟨by simp, by simp [hinvalid], by simp [hinvalid], by simp [hinvalid], fun v => by simp [hinvalid]⟩
    · by_cases hplus : b = 43
      · subst hplus
        have hminb : isMinusByte 43 = false := rfl
        have hplusb : isPlusByte 43 = true := rfl
        by_cases hrest : rest = []
        · subst hrest
          have hinvalid : ¬ ValidWholeNumberSyntax [43] := by
            intro hv
            rcases validWhole_cases_elim hv with ⟨_, hne, _⟩ | ⟨_, hne, _⟩ | ⟨hp, _⟩
            · exact hne rfl
            · exact absurd hne (by decide)
            · exact hp rfl
          have hpq : parseQueryInteger [43] minVal maxVal = .err .invalidDigit := by
            dsimp only [parseQueryInteger]
            rw [hminb, hplusb]
            rfl
          rw [hpq]
          refine ⟨by simp, by simp [hinvalid], by simp [hinvalid], by simp [hinvalid], fun v => by simp [hinvalid]⟩
        · have hne : rest.isEmpty = false := by simp [hrest]
          by_cases hall : rest.all isDigitByte = true
          · have hd : ∀ x ∈ rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
            have hvalid : ValidWholeNumberSyntax (43 :: rest) :=
              Or.inr (Or.inl ⟨rest, rfl, hrest, hd⟩)
            have hmath : wholeNumberMathValue (43 :: rest) = (evalDecimal rest : Int) := rfl
            have hgeMin : longMin ≤ (evalDecimal rest : Int) := by
              have hnn : (0 : Int) ≤ (evalDecimal rest : Int) := Int.natCast_nonneg _
              have hm : longMin ≤ 0 := by decide
              omega
            have hpq_eq : parseQueryInteger (43 :: rest) minVal maxVal =
                match parseDecPosAux 0 rest with
                | none => .err .tooLarge
                | some n => if n < minVal then .err .tooSmall else if n > maxVal then .err .tooLarge else .ok n := by
              simp only [parseQueryInteger, hminb, hplusb, Bool.or_false, ↓reduceIte, hne, hall,
                Bool.not_true, Bool.or_self, Bool.false_eq_true]
            rw [hpq_eq]
            cases hp : parseDecPosAux 0 rest with
            | none =>
              have hgtMax : (evalDecimal rest : Int) > longMax := by
                by_cases hle : (evalDecimal rest : Int) ≤ longMax
                · exfalso
                  have hsome := (parseDecPos_0_iff rest hd (evalDecimal rest : Int)).mpr ⟨rfl, by omega⟩
                  rw [hp] at hsome
                  cases hsome
                · omega
              rw [← hmath] at hgtMax
              exact queryIntSpec_of_pos_overflow hvalid hgtMax
            | some n =>
              have hnspec := (parseDecPos_0_iff rest hd n).mp hp
              have hlr : isLongRange n := ⟨by omega, hnspec.2⟩
              rw [← hmath] at hnspec
              exact queryIntSpec_of_parsed hvalid hnspec.1 hlr
          · have hnot : ¬ ∀ x ∈ rest, isDigitByte x = true := by
              intro hc; apply hall; simpa [List.all_eq_true] using hc
            have hinvalid : ¬ ValidWholeNumberSyntax (43 :: rest) := by
              intro hv
              rcases validWhole_cases_elim hv with ⟨_, _, hd⟩ | ⟨hm, _⟩ | ⟨hp, _⟩
              · exact hnot hd
              · exact absurd hm (by decide)
              · exact hp rfl
            have hfalse : rest.all isDigitByte = false := by
              cases h : rest.all isDigitByte <;> simp_all
            have hpq : parseQueryInteger (43 :: rest) minVal maxVal = .err .invalidDigit := by
              simp only [parseQueryInteger, hminb, hplusb, Bool.or_false, ↓reduceIte, hne, hfalse,
                Bool.not_false, Bool.or_true]
            rw [hpq]
            refine ⟨by simp, by simp [hinvalid], by simp [hinvalid], by simp [hinvalid], fun v => by simp [hinvalid]⟩
      · have hminb : isMinusByte b = false := by simp [isMinusByte, hminus]
        have hplusb : isPlusByte b = false := by simp [isPlusByte, hplus]
        by_cases hall : (b :: rest).all isDigitByte = true
        · have hd : ∀ x ∈ b :: rest, isDigitByte x = true := by simpa [List.all_eq_true] using hall
          have hvalid : ValidWholeNumberSyntax (b :: rest) :=
            Or.inl ⟨List.cons_ne_nil b rest, hd⟩
          have hmath : wholeNumberMathValue (b :: rest) = (evalDecimal (b :: rest) : Int) := by
            simp [wholeNumberMathValue, hplus, hminus]
          have hgeMin : longMin ≤ (evalDecimal (b :: rest) : Int) := by
            have hnn : (0 : Int) ≤ (evalDecimal (b :: rest) : Int) := Int.natCast_nonneg _
            have hm : longMin ≤ 0 := by decide
            omega
          have hpq_eq : parseQueryInteger (b :: rest) minVal maxVal =
              match parseDecPosAux 0 (b :: rest) with
              | none => .err .tooLarge
              | some n => if n < minVal then .err .tooSmall else if n > maxVal then .err .tooLarge else .ok n := by
            simp only [parseQueryInteger, hminb, hplusb, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, List.isEmpty_cons, hall, Bool.not_true]
          rw [hpq_eq]
          cases hp : parseDecPosAux 0 (b :: rest) with
          | none =>
            have hgtMax : (evalDecimal (b :: rest) : Int) > longMax := by
              by_cases hle : (evalDecimal (b :: rest) : Int) ≤ longMax
              · exfalso
                have hsome := (parseDecPos_0_iff (b :: rest) hd (evalDecimal (b :: rest) : Int)).mpr ⟨rfl, by omega⟩
                rw [hp] at hsome
                cases hsome
              · omega
            rw [← hmath] at hgtMax
            exact queryIntSpec_of_pos_overflow hvalid hgtMax
          | some n =>
            have hnspec := (parseDecPos_0_iff (b :: rest) hd n).mp hp
            have hlr : isLongRange n := ⟨by omega, hnspec.2⟩
            rw [← hmath] at hnspec
            exact queryIntSpec_of_parsed hvalid hnspec.1 hlr
        · have hnot : ¬ ∀ x ∈ b :: rest, isDigitByte x = true := by
            intro hc; apply hall; simpa [List.all_eq_true] using hc
          have hinvalid : ¬ ValidWholeNumberSyntax (b :: rest) := by
            intro hv
            rcases validWhole_cases_elim hv with ⟨hp, _⟩ | ⟨hm, _⟩ | ⟨_, _, hd⟩
            · exact hplus hp
            · exact hminus hm
            · exact hnot hd
          have hfalse : (b :: rest).all isDigitByte = false := by
            cases h : (b :: rest).all isDigitByte <;> simp_all
          have hpq : parseQueryInteger (b :: rest) minVal maxVal = .err .invalidDigit := by
            simp only [parseQueryInteger, hminb, hplusb, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, List.isEmpty_cons, hfalse, Bool.not_false, Bool.false_or]
          rw [hpq]
          refine ⟨by simp, by simp [hinvalid], by simp [hinvalid], by simp [hinvalid], fun v => by simp [hinvalid]⟩

theorem parseQueryInteger_ok_bounds {bytes : List UInt8} {minVal maxVal v : Int}
    (h : parseQueryInteger bytes minVal maxVal = .ok v) :
    isLongRange v ∧ minVal ≤ v ∧ v ≤ maxVal := by
  have hs := ((parseQueryInteger_spec bytes minVal maxVal).2.2.2.2 v).mp h
  exact hs.2.2

theorem parseQueryInteger_empty_window_never_ok {minVal maxVal : Int}
    (h : minVal > maxVal) (bytes : List UInt8) :
    ∀ v, parseQueryInteger bytes minVal maxVal ≠ .ok v := by
  intro v hok
  have hb := parseQueryInteger_ok_bounds hok
  omega

theorem parseQueryInteger_agrees_with_readWholeNumber (bytes : List UInt8) (v : Int) :
    parseQueryInteger bytes longMin longMax = .ok v ↔ readWholeNumber bytes = some v := by
  rw [(parseQueryInteger_spec bytes longMin longMax).2.2.2.2 v]
  rw [readWholeNumber_spec bytes v]
  constructor
  · rintro ⟨hv, hmath, hlr, _⟩
    exact ⟨hv, hmath, hlr⟩
  · rintro ⟨hv, hmath, hlr⟩
    exact ⟨hv, hmath, hlr, hlr.1, hlr.2⟩

theorem queryIntegerRejectionText_bounds_and_injective :
    (∀ f, (queryIntegerRejectionText f).length < extractorRejectionTextCapacity) ∧
    (∀ f, ∃ msg, msg ≠ "" ∧ queryIntegerRejectionText f = "Query deserialize error: " ++ msg) ∧
    (∀ f1 f2, queryIntegerParseErrorText f1 = queryIntegerParseErrorText f2 → f1 = f2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f; cases f <;> decide
  · intro f; refine ⟨queryIntegerParseErrorText f, ?_, rfl⟩; cases f <;> decide
  · intro f1 f2 h
    cases f1 <;> cases f2 <;> simp_all [queryIntegerParseErrorText]

-- ============================================================================
-- 9. Conformance Vectors (Curated Adversarial + Bounded Exhaustive)
-- ============================================================================

private def genStrings : List UInt8 → Nat → List (List UInt8)
  | _, 0 => [[]]
  | alpha, n + 1 =>
    let shorter := genStrings alpha n
    shorter.flatMap (fun s => alpha.map (fun c => c :: s))

private def genUpTo (alpha : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 => genUpTo alpha n ++ genStrings alpha (n + 1)

private def wholeAlpha : List UInt8 :=
  [48, 57, 43, 45, 32, 120] -- '0', '9', '+', '-', ' ', 'x'

private def contentLengthAlpha : List UInt8 :=
  [48, 49, 45, 32, 97] -- '0', '1', '-', ' ', 'a'

private def chunkAlpha : List UInt8 :=
  [48, 102, 59, 9, 10, 32] -- '0', 'f', ';', '\t', '\n', ' '

private def queryAlpha : List UInt8 :=
  [48, 53, 43, 45, 120] -- '0', '5', '+', '-', 'x'

private def curatedWholeInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "+"
  , bytesOf "-"
  , bytesOf "++1"
  , bytesOf "--1"
  , bytesOf "+-1"
  , bytesOf "-+1"
  , bytesOf " 1"
  , bytesOf "1 "
  , bytesOf "\t1"
  , bytesOf "+ 1"
  , bytesOf "- 1"
  , bytesOf "1\r"
  , bytesOf "1\n"
  , bytesOf "0"
  , bytesOf "+0"
  , bytesOf "-0"
  , bytesOf "00"
  , bytesOf "0000000000000000000000"
  , bytesOf "+007"
  , bytesOf "-007"
  , bytesOf "0x10"
  , bytesOf "0X10"
  , bytesOf "0b10"
  , bytesOf "0o10"
  , bytesOf "+0x10"
  , bytesOf "-0x10"
  , bytesOf "9223372036854775807"
  , bytesOf "9223372036854775808"
  , bytesOf "+9223372036854775807"
  , bytesOf "+9223372036854775808"
  , bytesOf "-9223372036854775808"
  , bytesOf "-9223372036854775809"
  , bytesOf "-9223372036854775807"
  , bytesOf "-0009223372036854775808"
  , bytesOf "99999999999999999999"
  , bytesOf "-99999999999999999999"
  , [0]
  , [49, 0]
  , [0, 49]
  , bytesOf "1a"
  , bytesOf "1.0"
  , bytesOf "1_0"
  , bytesOf "1,000"
  , [128]
  , [49, 255]
  ]

private def wholeVectorInputs : List (List UInt8) :=
  curatedWholeInputs ++ genUpTo wholeAlpha 3

private def curatedContentLengthInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "0"
  , bytesOf "00"
  , bytesOf "007"
  , bytesOf "1"
  , bytesOf "42"
  , bytesOf "65536"
  , bytesOf "+0"
  , bytesOf "+1"
  , bytesOf "-0"
  , bytesOf "-1"
  , bytesOf "+"
  , bytesOf "-"
  , bytesOf " 5"
  , bytesOf "5 "
  , bytesOf "\t5"
  , bytesOf "5\t"
  , bytesOf "5\r"
  , bytesOf "5\n"
  , bytesOf "5, 5"
  , bytesOf "5, 10"
  , bytesOf "0, 0"
  , bytesOf "5;ext"
  , bytesOf "0x10"
  , bytesOf "0b1"
  , bytesOf "0o7"
  , bytesOf "5a"
  , bytesOf "a5"
  , [0, 53]
  , [53, 0]
  , [128]
  , bytesOf "9223372036854775807"
  , bytesOf "9223372036854775808"
  , bytesOf "18446744073709551615"
  , bytesOf "99999999999999999999"
  , bytesOf "00009223372036854775807"
  ]

private def contentLengthVectorInputs : List (List UInt8) :=
  curatedContentLengthInputs ++ genUpTo contentLengthAlpha 3

private def curatedChunkInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf ";"
  , bytesOf ";ext=1"
  , bytesOf "0"
  , bytesOf "00"
  , bytesOf "5"
  , bytesOf "a"
  , bytesOf "F"
  , bytesOf "1aF"
  , bytesOf "deadBEEF"
  , bytesOf "0000000000000000000f"
  , bytesOf "+5"
  , bytesOf "-5"
  , bytesOf "+0"
  , bytesOf "-0"
  , bytesOf "0x5"
  , bytesOf "0X5"
  , bytesOf " 5"
  , bytesOf "5 "
  , bytesOf "5 ;ext=1"
  , bytesOf "\t5"
  , bytesOf "5\t;a"
  , bytesOf "5;\t"
  , bytesOf "5; \t a=b"
  , bytesOf "5;\r"
  , bytesOf "5;\n"
  , bytesOf "5;a\nb"
  , bytesOf "5;a\rb"
  , [53, 59, 0]
  , [53, 59, 31]
  , [53, 59, 127]
  , [53, 59, 11]
  , [53, 59, 12]
  , bytesOf "5;a=\t1"
  , bytesOf "5;foo=bar;baz=1"
  , bytesOf "5;;;"
  , [53, 59, 128]
  , [53, 59, 255]
  , bytesOf "0fffffffffffffff"
  , bytesOf "1000000000000000"
  , bytesOf "100000000000000f"
  , bytesOf "1000000000000010"
  , bytesOf "0001000000000000000f"
  , bytesOf "7fffffffffffffff"
  , bytesOf "8000000000000000"
  , bytesOf "ffffffffffffffff"
  , bytesOf "10000000000000000"
  ]

private def chunkVectorInputs : List (List UInt8) :=
  curatedChunkInputs ++ genUpTo chunkAlpha 3

private def curatedQueryInputs : List (List UInt8 × Int × Int) :=
  [ (bytesOf "", 1, 200)
  , (bytesOf "+", 1, 200)
  , (bytesOf "-", 1, 200)
  , (bytesOf "0", 1, 200)
  , (bytesOf "+0", 1, 200)
  , (bytesOf "-0", 1, 200)
  , (bytesOf "1", 1, 200)
  , (bytesOf "200", 1, 200)
  , (bytesOf "201", 1, 200)
  , (bytesOf "-1", 1, 200)
  , (bytesOf "500", 1, 200)
  , (bytesOf "+5x", 1, 200)
  , (bytesOf "abc", 1, 200)
  , (bytesOf "--1", 1, 200)
  , (bytesOf " 1", 1, 200)
  , (bytesOf "1 ", 1, 200)
  , (bytesOf "0x10", 1, 200)
  , (bytesOf "99999999999999999999", 1, 200)
  , (bytesOf "-99999999999999999999", 1, 200)
  , (bytesOf "9223372036854775807", 1, 200)
  , (bytesOf "-9223372036854775808", 1, 200)
  , (bytesOf "9223372036854775808", 1, 200)
  , (bytesOf "-9223372036854775809", 1, 200)
  , (bytesOf "-9223372036854775808", longMin, longMax)
  , (bytesOf "9223372036854775807", longMin, longMax)
  , (bytesOf "-9223372036854775809", longMin, longMax)
  , (bytesOf "9223372036854775808", longMin, longMax)
  , (bytesOf "+9223372036854775808", longMin, longMax)
  , (bytesOf "-0009223372036854775808", longMin, longMax)
  , (bytesOf "+0", longMin, longMax)
  , (bytesOf "-101", -100, -10)
  , (bytesOf "-100", -100, -10)
  , (bytesOf "-10", -100, -10)
  , (bytesOf "-9", -100, -10)
  , (bytesOf "0", -100, -10)
  , (bytesOf "5", -100, -10)
  , (bytesOf "-99999999999999999999", -100, -10)
  , (bytesOf "99999999999999999999", -100, -10)
  , (bytesOf "-1", 0, 0)
  , (bytesOf "0", 0, 0)
  , (bytesOf "+0", 0, 0)
  , (bytesOf "-0", 0, 0)
  , (bytesOf "1", 0, 0)
  , (bytesOf "0", 10, 5)
  , (bytesOf "7", 10, 5)
  , (bytesOf "12", 10, 5)
  , (bytesOf "-99999999999999999999", 10, 5)
  , (bytesOf "99999999999999999999", 10, 5)
  ]

private def queryVectorInputs : List (List UInt8 × Int × Int) :=
  curatedQueryInputs ++ (genUpTo queryAlpha 3).map (fun bs => (bs, 0, 50))

-- ============================================================================
-- 10. C3 Conformance Test Generation
-- ============================================================================

private def emitOptionLongEntry (fnModel : List UInt8 → Option Int) (bs : List UInt8) : String :=
  match fnModel bs with
  | some v => "\t{ .input = " ++ c3Bytes bs ++ ", .expected_ok = " ++ c3Bool true ++ ", .expected_value = " ++ c3Long v ++ " }"
  | none => "\t{ .input = " ++ c3Bytes bs ++ ", .expected_ok = " ++ c3Bool false ++ ", .expected_value = " ++ c3Long 0 ++ " }"

private def emitQueryOutcome : QueryIntOutcome → String
  | .ok _ => "LeanNumbersQueryOutcome.OK"
  | .err .empty => "LeanNumbersQueryOutcome.EMPTY"
  | .err .invalidDigit => "LeanNumbersQueryOutcome.INVALID_DIGIT"
  | .err .tooLarge => "LeanNumbersQueryOutcome.TOO_LARGE"
  | .err .tooSmall => "LeanNumbersQueryOutcome.TOO_SMALL"

private def emitQueryEntry (entry : List UInt8 × Int × Int) : String :=
  let (bs, minV, maxV) := entry
  let out := parseQueryInteger bs minV maxV
  let (val, errText) := match out with
    | .ok v => (v, "")
    | .err f => (0, queryIntegerParseErrorText f)
  "\t{ .input = " ++ c3Bytes bs ++
  ", .min_value = " ++ c3Long minV ++
  ", .max_value = " ++ c3Long maxV ++
  ", .expected_outcome = " ++ emitQueryOutcome out ++
  ", .expected_value = " ++ c3Long val ++
  ", .expected_error_text = " ++ c3Text errText ++ " }"

private def emitOptionLongArray (constName : String) (fnModel : List UInt8 → Option Int)
    (inputs : List (List UInt8)) : String :=
  let entries := inputs.map (emitOptionLongEntry fnModel)
  "const LeanNumbersOptionLongVector[" ++ toString inputs.length ++ "] " ++ constName ++ " = {\n" ++
  String.intercalate ",\n" entries ++ "\n};\n"

private def emitQueryArray (constName : String) (inputs : List (List UInt8 × Int × Int)) : String :=
  let entries := inputs.map emitQueryEntry
  "const LeanNumbersQueryVector[" ++ toString inputs.length ++ "] " ++ constName ++ " = {\n" ++
  String.intercalate ",\n" entries ++ "\n};\n"

private def c3Header : String :=
  "module foundation::http;\n\n" ++
  "import std::core::string;\n\n" ++
  "struct LeanNumbersOptionLongVector\n{\n" ++
  "\tString input;\n" ++
  "\tbool expected_ok;\n" ++
  "\tlong expected_value;\n" ++
  "}\n\n" ++
  "enum LeanNumbersQueryOutcome : int\n{\n" ++
  "\tOK,\n" ++
  "\tEMPTY,\n" ++
  "\tINVALID_DIGIT,\n" ++
  "\tTOO_LARGE,\n" ++
  "\tTOO_SMALL,\n" ++
  "}\n\n" ++
  "struct LeanNumbersQueryVector\n{\n" ++
  "\tString input;\n" ++
  "\tlong min_value;\n" ++
  "\tlong max_value;\n" ++
  "\tLeanNumbersQueryOutcome expected_outcome;\n" ++
  "\tlong expected_value;\n" ++
  "\tString expected_error_text;\n" ++
  "}\n\n"

private def c3Footer : String :=
  "\nfn void assert_lean_numbers_option_long(bool actual_ok, long actual_value, bool expected_ok, long expected_value, String kind, sz vector_index)\n" ++
  "{\n" ++
  "\tif (expected_ok)\n\t{\n" ++
  "\t\tassert(actual_ok, \"%s vector %d expected ok\", kind, vector_index);\n" ++
  "\t\tassert(actual_value == expected_value, \"%s vector %d value mismatch\", kind, vector_index);\n" ++
  "\t}\n" ++
  "\telse\n\t{\n" ++
  "\t\tassert(!actual_ok, \"%s vector %d expected error\", kind, vector_index);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_numbers_whole_number_conformance() @test\n{\n" ++
  "\tforeach (vector_index, vector : LEAN_NUMBERS_WHOLE_VECTORS)\n\t{\n" ++
  "\t\tlong? actual = read_the_whole_number_from_the_text_span(vector.input);\n" ++
  "\t\tif (try actual_value = actual)\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(true, actual_value, vector.expected_ok, vector.expected_value, \"whole_number\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t\telse\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(false, 0L, vector.expected_ok, vector.expected_value, \"whole_number\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_numbers_content_length_conformance() @test\n{\n" ++
  "\tforeach (vector_index, vector : LEAN_NUMBERS_CONTENT_LENGTH_VECTORS)\n\t{\n" ++
  "\t\tlong? actual = parse_the_content_length(vector.input);\n" ++
  "\t\tif (try actual_value = actual)\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(true, actual_value, vector.expected_ok, vector.expected_value, \"content_length\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t\telse\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(false, 0L, vector.expected_ok, vector.expected_value, \"content_length\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_numbers_chunk_size_conformance() @test\n{\n" ++
  "\tforeach (vector_index, vector : LEAN_NUMBERS_CHUNK_SIZE_VECTORS)\n\t{\n" ++
  "\t\tlong? actual = parse_the_chunk_size(vector.input);\n" ++
  "\t\tif (try actual_value = actual)\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(true, actual_value, vector.expected_ok, vector.expected_value, \"chunk_size\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t\telse\n\t\t{\n" ++
  "\t\t\tassert_lean_numbers_option_long(false, 0L, vector.expected_ok, vector.expected_value, \"chunk_size\", vector_index);\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_numbers_query_integer_conformance() @test\n{\n" ++
  "\tforeach (vector_index, vector : LEAN_NUMBERS_QUERY_VECTORS)\n\t{\n" ++
  "\t\tlong? actual_number = parse_the_query_integer(vector.input, vector.min_value, vector.max_value);\n" ++
  "\t\tif (vector.expected_outcome == LeanNumbersQueryOutcome.OK)\n\t\t{\n" ++
  "\t\t\tif (try actual_value = actual_number)\n\t\t\t{\n" ++
  "\t\t\t\tassert(actual_value == vector.expected_value, \"query_integer vector %d value mismatch\", vector_index);\n" ++
  "\t\t\t}\n" ++
  "\t\t\telse\n\t\t\t{\n" ++
  "\t\t\t\tassert(false, \"query_integer vector %d expected ok\", vector_index);\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t\telse\n\t\t{\n" ++
  "\t\t\tif (catch actual_fault = actual_number)\n\t\t\t{\n" ++
  "\t\t\t\tString actual_error_text = query_integer_parse_error_text(actual_fault);\n" ++
  "\t\t\t\tassert(actual_error_text == vector.expected_error_text, \"query_integer vector %d error text mismatch\", vector_index);\n" ++
  "\t\t\t\tswitch (vector.expected_outcome)\n\t\t\t\t{\n" ++
  "\t\t\t\t\tcase LeanNumbersQueryOutcome.EMPTY:\n" ++
  "\t\t\t\t\t\tassert(actual_fault == QUERY_INTEGER_EMPTY, \"query_integer vector %d fault empty\", vector_index);\n" ++
  "\t\t\t\t\tcase LeanNumbersQueryOutcome.INVALID_DIGIT:\n" ++
  "\t\t\t\t\t\tassert(actual_fault == QUERY_INTEGER_INVALID_DIGIT, \"query_integer vector %d fault invalid digit\", vector_index);\n" ++
  "\t\t\t\t\tcase LeanNumbersQueryOutcome.TOO_LARGE:\n" ++
  "\t\t\t\t\t\tassert(actual_fault == QUERY_INTEGER_TOO_LARGE, \"query_integer vector %d fault too large\", vector_index);\n" ++
  "\t\t\t\t\tcase LeanNumbersQueryOutcome.TOO_SMALL:\n" ++
  "\t\t\t\t\t\tassert(actual_fault == QUERY_INTEGER_TOO_SMALL, \"query_integer vector %d fault too small\", vector_index);\n" ++
  "\t\t\t\t\tcase LeanNumbersQueryOutcome.OK:\n" ++
  "\t\t\t\t\t\tassert(false, \"query_integer vector %d unreachable\", vector_index);\n" ++
  "\t\t\t\t}\n" ++
  "\t\t\t}\n" ++
  "\t\t\telse\n\t\t\t{\n" ++
  "\t\t\t\tassert(false, \"query_integer vector %d expected fault\", vector_index);\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "fn void lean_numbers_query_rejection_texts_conformance() @test\n{\n" ++
  "\t@pool()\n\t{\n" ++
  "\t\tfault[4] faults = { QUERY_INTEGER_EMPTY, QUERY_INTEGER_INVALID_DIGIT, QUERY_INTEGER_TOO_LARGE, QUERY_INTEGER_TOO_SMALL };\n" ++
  "\t\tString[4] expected_texts = {\n" ++
  "\t\t\t" ++ c3Text (queryIntegerRejectionText .empty) ++ ",\n" ++
  "\t\t\t" ++ c3Text (queryIntegerRejectionText .invalidDigit) ++ ",\n" ++
  "\t\t\t" ++ c3Text (queryIntegerRejectionText .tooLarge) ++ ",\n" ++
  "\t\t\t" ++ c3Text (queryIntegerRejectionText .tooSmall) ++ "\n" ++
  "\t\t};\n" ++
  "\t\tforeach (fault_index, current_fault : faults)\n\t\t{\n" ++
  "\t\t\tString full_rejection = string::tformat(\"Query deserialize error: %s\", query_integer_parse_error_text(current_fault));\n" ++
  "\t\t\tassert(full_rejection == expected_texts[fault_index], \"rejection_text vector %d mismatch\", fault_index);\n" ++
  "\t\t\tassert(full_rejection.len < EXTRACTOR_REJECTION_TEXT_CAPACITY, \"rejection_text vector %d capacity\", fault_index);\n" ++
  "\t\t}\n" ++
  "\t};\n" ++
  "}\n"

def generated : List (String × String) :=
  [ ("lean_numbers_conformance_test.c3",
      c3Header ++
      emitOptionLongArray "LEAN_NUMBERS_WHOLE_VECTORS" readWholeNumber wholeVectorInputs ++ "\n" ++
      emitOptionLongArray "LEAN_NUMBERS_CONTENT_LENGTH_VECTORS" parseContentLength contentLengthVectorInputs ++ "\n" ++
      emitOptionLongArray "LEAN_NUMBERS_CHUNK_SIZE_VECTORS" parseChunkSize chunkVectorInputs ++ "\n" ++
      emitQueryArray "LEAN_NUMBERS_QUERY_VECTORS" queryVectorInputs ++
      c3Footer)
  ]

end HttpServerSpec.Numbers
