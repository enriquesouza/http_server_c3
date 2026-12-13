import HttpServerSpec.Emit

namespace HttpServerSpec.Tokens

open HttpServerSpec.Emit

/-!
  Formal specification, executable model, theorems, and conformance vectors for
  `http_server_c3` token, target printable, header control-byte, header writable,
  and framing header checks:
  - `src/request.c3`:
    - `check_if_the_text_is_a_token`
    - target printable check used by `parse_the_request_target`
    - `check_if_the_header_section_carries_no_stray_control_byte`
  - `src/response.c3`:
    - `check_if_the_header_text_is_writable`
    - `check_if_the_header_is_writable`
    - `check_if_the_header_is_framing`
-/

/-! ## 1. Executable Model (byte-for-byte mirror of C3 + std::core::ascii/string) -/

def asciiIsControl (b : UInt8) : Bool :=
  b.toNat < 32 || b.toNat == 127

def asciiIsGraph (b : UInt8) : Bool :=
  33 ≤ b.toNat && b.toNat ≤ 126

def asciiToUpper (b : UInt8) : UInt8 :=
  if 97 ≤ b.toNat && b.toNat ≤ 122 then UInt8.ofNat (b.toNat - 32) else b

def asciiToLower (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat && b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

def createAsciiSet : List UInt8 → Nat
  | [] => 0
  | b :: rest => (1 <<< b.toNat) ||| createAsciiSet rest

def asciiSetContains (mask : Nat) (b : UInt8) : Bool :=
  b.toNat < 128 && ((mask >>> b.toNat) &&& 1) == 1

def requestTokenSetBytes : List UInt8 :=
  [ 33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126
  , 48, 49, 50, 51, 52, 53, 54, 55, 56, 57
  , 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90
  , 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122
  ]

def requestTokenMask : Nat :=
  createAsciiSet requestTokenSetBytes

def checkIfTheTextIsAToken (text : List UInt8) : Bool :=
  if text.isEmpty then false
  else text.all (fun b => asciiSetContains requestTokenMask b)

def checkTargetPrintable (target : List UInt8) : Bool :=
  match target with
  | [] => false
  | b :: _ => b == 47 && target.all asciiIsGraph

def checkHeaderSectionLoop (prev : Option UInt8) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b == 9 then
      checkHeaderSectionLoop (some 9) rest
    else if b == 13 then
      match rest with
      | 10 :: _ => checkHeaderSectionLoop (some 13) rest
      | _ => false
    else if b == 10 then
      match prev with
      | some 13 => checkHeaderSectionLoop (some 10) rest
      | _ => false
    else if asciiIsControl b then
      false
    else
      checkHeaderSectionLoop (some b) rest

def checkIfTheHeaderSectionCarriesNoStrayControlByte (sectionBytes : List UInt8) : Bool :=
  checkHeaderSectionLoop none sectionBytes

def checkIfTheHeaderTextIsWritable (text : List UInt8) : Bool :=
  !(text.any (fun b => b != 9 && asciiIsControl b))

def checkIfTheHeaderIsWritable (name value : List UInt8) : Bool :=
  checkIfTheTextIsAToken name && checkIfTheHeaderTextIsWritable value

def asciiCompareIgnoreCase : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
    if (asciiToUpper x).toNat < (asciiToUpper y).toNat then -1
    else if (asciiToUpper y).toNat < (asciiToUpper x).toNat then 1
    else asciiCompareIgnoreCase xs ys

def contentLengthBytes : List UInt8 :=
  [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]

def transferEncodingBytes : List UInt8 :=
  [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]

def checkIfTheHeaderIsFraming (name : List UInt8) : Bool :=
  asciiCompareIgnoreCase name contentLengthBytes == 0 ||
  asciiCompareIgnoreCase name transferEncodingBytes == 0

def formatHeaderLine (name value : List UInt8) : List UInt8 :=
  name ++ [58, 32] ++ value ++ [13, 10]


/-! ## 2. Declarative Specifications (independent of model loops/bitmasks) -/

def isVchar (b : UInt8) : Prop :=
  33 ≤ b.toNat ∧ b.toNat ≤ 126

def isHttpDelimiterByte (b : UInt8) : Bool :=
  b.toNat == 34 || b.toNat == 40 || b.toNat == 41 || b.toNat == 44 ||
  b.toNat == 47 || b.toNat == 58 || b.toNat == 59 || b.toNat == 60 ||
  b.toNat == 61 || b.toNat == 62 || b.toNat == 63 || b.toNat == 64 ||
  b.toNat == 91 || b.toNat == 92 || b.toNat == 93 || b.toNat == 123 ||
  b.toNat == 125

def isRfc9110Tchar (b : UInt8) : Prop :=
  isVchar b ∧ isHttpDelimiterByte b = false

def isRfc9110TcharBool (b : UInt8) : Bool :=
  (33 ≤ b.toNat && b.toNat ≤ 126) && !isHttpDelimiterByte b

def TokenSpec (text : List UInt8) : Prop :=
  text ≠ [] ∧ ∀ b ∈ text, isRfc9110Tchar b

def TargetPrintableSpec (target : List UInt8) : Prop :=
  (∃ tail, target = 47 :: tail) ∧ ∀ b ∈ target, isVchar b

def isSafeHeaderByte (b : UInt8) : Prop :=
  b.toNat = 9 ∨ (32 ≤ b.toNat ∧ b.toNat ≤ 126) ∨ 128 ≤ b.toNat

inductive HeaderSectionValid : List UInt8 → Prop where
  | nil : HeaderSectionValid []
  | crlf : ∀ rest, HeaderSectionValid rest → HeaderSectionValid (13 :: 10 :: rest)
  | safe : ∀ b rest, isSafeHeaderByte b → HeaderSectionValid rest → HeaderSectionValid (b :: rest)

def HeaderTextWritableSpec (text : List UInt8) : Prop :=
  ∀ b ∈ text, isSafeHeaderByte b

def HeaderWritableSpec (name value : List UInt8) : Prop :=
  TokenSpec name ∧ HeaderTextWritableSpec value

def HeaderFramingSpec (name : List UInt8) : Prop :=
  name.map asciiToLower = contentLengthBytes ∨
  name.map asciiToLower = transferEncodingBytes


/-! ## 3. Helper Lemmas and Theorems -/

private def checkByteRange (p : UInt8 → Bool) : Nat → Nat → Bool
  | 0, base => p (UInt8.ofNat base)
  | d + 1, base => checkByteRange p d base && checkByteRange p d (base + 2 ^ d)

private theorem checkByteRange_lt {p : UInt8 → Bool} :
    ∀ d base n, base ≤ n → n < base + 2 ^ d →
      checkByteRange p d base = true → p (UInt8.ofNat n) = true := by
  intro d
  induction d with
  | zero =>
    intro base n h1 h2 hc
    have : n = base := by omega
    subst this
    exact hc
  | succ d ih =>
    intro base n h1 h2 hc
    simp only [checkByteRange, Bool.and_eq_true] at hc
    by_cases hmid : n < base + 2 ^ d
    · exact ih base n h1 hmid hc.1
    · exact ih (base + 2 ^ d) n (by omega) (by rw [Nat.pow_succ] at h2; omega) hc.2

private theorem u8_lt_256 (b : UInt8) : b.toNat < 256 := UInt8.toNat_lt b

private theorem u8_eq_of_toNat_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat_inj.mp h

private theorem forall_u8_of_checkByteRange {P : UInt8 → Bool}
    (h : checkByteRange P 8 0 = true) :
    ∀ b : UInt8, P b = true := by
  intro b
  have hb := checkByteRange_lt 8 0 b.toNat (Nat.zero_le _) (u8_lt_256 b) h
  simpa [UInt8.ofNat_toNat] using hb

private theorem requestTokenMask_eq_tcharBool :
    ∀ b : UInt8, asciiSetContains requestTokenMask b = isRfc9110TcharBool b := by
  have h :
      checkByteRange
        (fun b => asciiSetContains requestTokenMask b == isRfc9110TcharBool b) 8 0 = true := by
    decide
  intro b
  exact beq_iff_eq.mp (forall_u8_of_checkByteRange h b)

private theorem isRfc9110TcharBool_iff (b : UInt8) :
    isRfc9110TcharBool b = true ↔ isRfc9110Tchar b := by
  simp only [isRfc9110TcharBool, isRfc9110Tchar, isVchar, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']

private theorem asciiIsGraph_iff_isVchar (b : UInt8) :
    asciiIsGraph b = true ↔ isVchar b := by
  simp only [asciiIsGraph, isVchar, Bool.and_eq_true, decide_eq_true_eq]

private theorem not_asciiIsControl_and_ne_cr_lf_iff (b : UInt8) :
    (b ≠ 13 ∧ b ≠ 10 ∧ (b = 9 ∨ asciiIsControl b = false)) ↔ isSafeHeaderByte b := by
  have h13 : b = 13 ↔ b.toNat = 13 := by rw [← UInt8.toNat_inj]; rfl
  have h10 : b = 10 ↔ b.toNat = 10 := by rw [← UInt8.toNat_inj]; rfl
  have h9 : b = 9 ↔ b.toNat = 9 := by rw [← UInt8.toNat_inj]; rfl
  have hlt : b.toNat < 256 := u8_lt_256 b
  unfold asciiIsControl isSafeHeaderByte
  simp only [ne_eq, h13, h10, h9, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    beq_eq_false_iff_ne]
  omega

private theorem isSafeHeaderByte_ne_10 {b : UInt8} (hs : isSafeHeaderByte b) : b ≠ 10 := by
  intro h
  subst h
  simp [isSafeHeaderByte] at hs

private theorem isSafeHeaderByte_ne_13 {b : UInt8} (hs : isSafeHeaderByte b) : b ≠ 13 := by
  intro h
  subst h
  simp [isSafeHeaderByte] at hs

private theorem isSafeHeaderByte_not_ctrl_or_tab {b : UInt8} (hs : isSafeHeaderByte b) :
    (b == 9 || !asciiIsControl b) = true := by
  have h9 : b = 9 ↔ b.toNat = 9 := by rw [← UInt8.toNat_inj]; rfl
  have hlt : b.toNat < 256 := u8_lt_256 b
  unfold isSafeHeaderByte at hs
  unfold asciiIsControl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, beq_eq_false_iff_ne, h9]
  rcases hs with h | ⟨h32, h126⟩ | h128
  · left; exact h
  · right; constructor <;> omega
  · right; constructor <;> omega

private theorem list_all_iff_forall_mem {α : Type} (p : α → Bool) (xs : List α) :
    xs.all p = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.all_cons, ih]

private theorem list_any_eq_false_iff {α : Type} (p : α → Bool) (xs : List α) :
    xs.any p = false ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.any_cons, Bool.or_eq_false_iff, ih]


/-! ### 3.1 Theorems for `check_if_the_text_is_a_token` -/

theorem checkIfTheTextIsAToken_iff_spec (text : List UInt8) :
    checkIfTheTextIsAToken text = true ↔ TokenSpec text := by
  unfold checkIfTheTextIsAToken TokenSpec
  cases text with
  | nil =>
    simp
  | cons b rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq,
      not_false_eq_true, true_and]
    rw [list_all_iff_forall_mem]
    constructor
    · intro h x hx
      have hmask := h x hx
      rw [requestTokenMask_eq_tcharBool, isRfc9110TcharBool_iff] at hmask
      exact hmask
    · intro h x hx
      rw [requestTokenMask_eq_tcharBool, isRfc9110TcharBool_iff]
      exact h x hx

theorem checkIfTheTextIsAToken_rejects_delimiters (text : List UInt8) (b : UInt8)
    (hb : b ∈ text) (hd : isHttpDelimiterByte b = true) :
    checkIfTheTextIsAToken text = false := by
  cases h : checkIfTheTextIsAToken text with
  | false => rfl
  | true =>
    have hspec := (checkIfTheTextIsAToken_iff_spec text).mp h
    have htchar := hspec.2 b hb
    rw [htchar.2] at hd
    cases hd

theorem checkIfTheTextIsAToken_rejects_ws_ctrl_nonascii (text : List UInt8) (b : UInt8)
    (hb : b ∈ text) (hbad : b.toNat ≤ 32 ∨ 127 ≤ b.toNat) :
    checkIfTheTextIsAToken text = false := by
  cases h : checkIfTheTextIsAToken text with
  | false => rfl
  | true =>
    have hspec := (checkIfTheTextIsAToken_iff_spec text).mp h
    have hv := (hspec.2 b hb).1
    unfold isVchar at hv
    omega

theorem checkIfTheTextIsAToken_append (xs ys : List UInt8)
    (hxs : checkIfTheTextIsAToken xs = true)
    (hys : checkIfTheTextIsAToken ys = true) :
    checkIfTheTextIsAToken (xs ++ ys) = true := by
  have hx := (checkIfTheTextIsAToken_iff_spec xs).mp hxs
  have hy := (checkIfTheTextIsAToken_iff_spec ys).mp hys
  apply (checkIfTheTextIsAToken_iff_spec (xs ++ ys)).mpr
  constructor
  · cases xs with
    | nil => exact absurd rfl hx.1
    | cons _ _ => simp
  · intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact hx.2 b h1
    · exact hy.2 b h2

theorem requestTokenMask_fits_uint128 :
    requestTokenMask < 2 ^ 128 := by
  decide


/-! ### 3.2 Theorems for target printable check (`parse_the_request_target`) -/

theorem checkTargetPrintable_iff_spec (target : List UInt8) :
    checkTargetPrintable target = true ↔ TargetPrintableSpec target := by
  unfold checkTargetPrintable TargetPrintableSpec
  cases target with
  | nil =>
    simp
  | cons b rest =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, asciiIsGraph_iff_isVchar]
    constructor
    · intro ⟨hb, ⟨hbv, hall⟩⟩
      rw [list_all_iff_forall_mem] at hall
      refine ⟨⟨rest, by subst hb; rfl⟩, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hbv
      · rw [← asciiIsGraph_iff_isVchar]
        exact hall x hmem
    · intro ⟨⟨tail, htail⟩, hall⟩
      have hslash : b = 47 := by
        cases htail
        rfl
      refine ⟨hslash, hall b (List.mem_cons_self), ?_⟩
      rw [list_all_iff_forall_mem]
      intro x hx
      rw [asciiIsGraph_iff_isVchar]
      exact hall x (List.mem_cons_of_mem b hx)

theorem checkTargetPrintable_rejects_non_slash_prefix (target : List UInt8)
    (h : target = [] ∨ ∃ b rest, target = b :: rest ∧ b ≠ 47) :
    checkTargetPrintable target = false := by
  cases h with
  | inl hempty =>
    subst hempty
    rfl
  | inr hex =>
    rcases hex with ⟨b, rest, rfl, hne⟩
    simp [checkTargetPrintable, hne]

theorem checkTargetPrintable_rejects_space_ctrl_nonascii (target : List UInt8) (b : UInt8)
    (hb : b ∈ target) (hbad : b.toNat ≤ 32 ∨ 127 ≤ b.toNat) :
    checkTargetPrintable target = false := by
  cases h : checkTargetPrintable target with
  | false => rfl
  | true =>
    have hspec := (checkTargetPrintable_iff_spec target).mp h
    have hv := hspec.2 b hb
    unfold isVchar at hv
    omega

theorem checkTargetPrintable_implies_nonempty (target : List UInt8)
    (h : checkTargetPrintable target = true) :
    1 ≤ target.length := by
  have hspec := (checkTargetPrintable_iff_spec target).mp h
  rcases hspec.1 with ⟨tail, rfl⟩
  simp


/-! ### 3.3 Theorems for `check_if_the_header_section_carries_no_stray_control_byte` -/

private theorem checkHeaderSectionLoop_of_valid :
    ∀ (bytes : List UInt8) (prev : Option UInt8),
      HeaderSectionValid bytes →
      checkHeaderSectionLoop prev bytes = true := by
  intro bytes prev hv
  induction hv generalizing prev with
  | nil =>
    rfl
  | crlf rest _ ih =>
    have h1 : checkHeaderSectionLoop prev (13 :: 10 :: rest) =
        checkHeaderSectionLoop (some 13) (10 :: rest) := rfl
    have h2 : checkHeaderSectionLoop (some 13) (10 :: rest) =
        checkHeaderSectionLoop (some 10) rest := rfl
    rw [h1, h2]
    exact ih (some 10)
  | safe b rest hb _ ih =>
    unfold checkHeaderSectionLoop
    have hne13 : b ≠ 13 := isSafeHeaderByte_ne_13 hb
    have hne10 : b ≠ 10 := isSafeHeaderByte_ne_10 hb
    by_cases h9 : b == 9
    · simp only [h9, ↓reduceIte]
      exact ih (some 9)
    · have hnotctrl : asciiIsControl b = false := by
        have hok := isSafeHeaderByte_not_ctrl_or_tab hb
        simp only [h9, Bool.false_or, Bool.not_eq_true'] at hok
        exact hok
      simp only [h9, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hne13, hne10, hnotctrl]
      exact ih (some b)

private theorem valid_of_checkHeaderSectionLoop
    (bytes : List UInt8) (prev : Option UInt8)
    (hprev : prev ≠ some 13)
    (hloop : checkHeaderSectionLoop prev bytes = true) :
    HeaderSectionValid bytes := by
  cases bytes with
  | nil =>
    exact HeaderSectionValid.nil
  | cons b rest =>
    unfold checkHeaderSectionLoop at hloop
    by_cases h9 : b == 9
    · have h9eq : b = 9 := beq_iff_eq.mp h9
      subst h9eq
      simp only [beq_self_eq_true, ↓reduceIte] at hloop
      have hrest := valid_of_checkHeaderSectionLoop rest (some 9) (by decide) hloop
      exact HeaderSectionValid.safe 9 rest (by simp [isSafeHeaderByte]) hrest
    · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hloop
      by_cases h13 : b == 13
      · have h13eq : b = 13 := beq_iff_eq.mp h13
        subst h13eq
        simp only [beq_self_eq_true, ↓reduceIte] at hloop
        cases rest with
        | nil =>
          cases hloop
        | cons b2 rest2 =>
          by_cases h10 : b2 = 10
          · subst h10
            have hstep : checkHeaderSectionLoop (some 13) (10 :: rest2) =
                checkHeaderSectionLoop (some 10) rest2 := rfl
            rw [hstep] at hloop
            have hrest2 := valid_of_checkHeaderSectionLoop rest2 (some 10) (by decide) hloop
            exact HeaderSectionValid.crlf rest2 hrest2
          · have hsplit :
                (match b2 :: rest2 with
                 | 10 :: _ => checkHeaderSectionLoop (some 13) (b2 :: rest2)
                 | _ => false) = false := by
              cases b2 with
              | ofBitVec bv =>
                have hne : UInt8.ofBitVec bv ≠ 10 := h10
                split
                · next heq =>
                  exfalso
                  exact hne (by injection heq)
                · rfl
            rw [hsplit] at hloop
            cases hloop
      · simp only [h13, Bool.false_eq_true, ↓reduceIte] at hloop
        by_cases h10 : b == 10
        · have h10eq : b = 10 := beq_iff_eq.mp h10
          subst h10eq
          simp only [beq_self_eq_true, ↓reduceIte] at hloop
          cases prev with
          | none => cases hloop
          | some p =>
            by_cases hp13 : p = 13
            · exact absurd (congrArg some hp13) hprev
            · cases hloop
        · simp only [h10, Bool.false_eq_true, ↓reduceIte] at hloop
          by_cases hctrl : asciiIsControl b
          · simp [hctrl] at hloop
          · simp only [hctrl, Bool.false_eq_true, ↓reduceIte] at hloop
            have hne13 : b ≠ 13 := fun h => h13 (beq_iff_eq.mpr h)
            have hne10 : b ≠ 10 := fun h => h10 (beq_iff_eq.mpr h)
            have hnotctrl : asciiIsControl b = false := by
              cases hc : asciiIsControl b
              · rfl
              · exact absurd hc hctrl
            have hsafe : isSafeHeaderByte b :=
              (not_asciiIsControl_and_ne_cr_lf_iff b).mp ⟨hne13, hne10, Or.inr hnotctrl⟩
            have hrest := valid_of_checkHeaderSectionLoop rest (some b)
              (fun h => hne13 (Option.some.inj h)) hloop
            exact HeaderSectionValid.safe b rest hsafe hrest
termination_by bytes.length

theorem checkHeaderSection_iff_valid (bytes : List UInt8) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte bytes = true ↔ HeaderSectionValid bytes := by
  unfold checkIfTheHeaderSectionCarriesNoStrayControlByte
  constructor
  · intro h
    exact valid_of_checkHeaderSectionLoop bytes none (by decide) h
  · intro hv
    exact checkHeaderSectionLoop_of_valid bytes none hv

private theorem headerSectionValid_mem_not_bad_ctrl {bytes : List UInt8}
    (hv : HeaderSectionValid bytes) :
    ∀ b ∈ bytes, b = 9 ∨ b = 13 ∨ b = 10 ∨ asciiIsControl b = false := by
  induction hv with
  | nil =>
    intro b hb
    cases hb
  | crlf rest _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb1
    · right; left; rfl
    · rcases List.mem_cons.mp hb1 with rfl | hb2
      · right; right; left; rfl
      · exact ih b hb2
  | safe x rest hs _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · have hok := isSafeHeaderByte_not_ctrl_or_tab hs
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
      rcases hok with h9 | hnc
      · left; exact h9
      · right; right; right; exact hnc
    · exact ih b hmem

private theorem not_headerSectionValid_append_13 (xs : List UInt8)
    (hv : HeaderSectionValid (xs ++ [13])) : False := by
  cases xs with
  | nil =>
    cases hv with
    | safe _ _ hs _ => exact isSafeHeaderByte_ne_13 hs rfl
  | cons a rest =>
    cases rest with
    | nil =>
      cases hv with
      | safe _ _ _ htail =>
        cases htail with
        | safe _ _ hs _ => exact isSafeHeaderByte_ne_13 hs rfl
    | cons b rest1 =>
      cases hv with
      | crlf _ hrest0 =>
        exact not_headerSectionValid_append_13 rest1 hrest0
      | safe _ _ _ hrest0 =>
        exact not_headerSectionValid_append_13 (b :: rest1) hrest0
termination_by xs.length

theorem checkHeaderSection_rejects_trailing_cr (xs : List UInt8) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte (xs ++ [13]) = false := by
  cases h : checkIfTheHeaderSectionCarriesNoStrayControlByte (xs ++ [13]) with
  | false => rfl
  | true =>
    exact absurd ((checkHeaderSection_iff_valid (xs ++ [13])).mp h)
      (not_headerSectionValid_append_13 xs)

theorem checkHeaderSection_rejects_leading_lf (ys : List UInt8) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte (10 :: ys) = false := by
  rfl

theorem checkHeaderSection_rejects_bad_ctrl (bytes : List UInt8) (b : UInt8)
    (hb : b ∈ bytes) (h9 : b ≠ 9) (h13 : b ≠ 13) (h10 : b ≠ 10)
    (hctrl : asciiIsControl b = true) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte bytes = false := by
  cases h : checkIfTheHeaderSectionCarriesNoStrayControlByte bytes with
  | false => rfl
  | true =>
    have hv := (checkHeaderSection_iff_valid bytes).mp h
    rcases headerSectionValid_mem_not_bad_ctrl hv b hb with rfl | rfl | rfl | hnc
    · exact absurd rfl h9
    · exact absurd rfl h13
    · exact absurd rfl h10
    · rw [hnc] at hctrl; cases hctrl

theorem checkHeaderSection_crlf_append (xs ys : List UInt8)
    (hxs : checkIfTheHeaderSectionCarriesNoStrayControlByte xs = true)
    (hys : checkIfTheHeaderSectionCarriesNoStrayControlByte ys = true) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte (xs ++ 13 :: 10 :: ys) = true := by
  have hx := (checkHeaderSection_iff_valid xs).mp hxs
  have hy := (checkHeaderSection_iff_valid ys).mp hys
  clear hxs hys
  apply (checkHeaderSection_iff_valid (xs ++ 13 :: 10 :: ys)).mpr
  induction hx with
  | nil => exact HeaderSectionValid.crlf ys hy
  | crlf rest _ ih => exact HeaderSectionValid.crlf (rest ++ 13 :: 10 :: ys) ih
  | safe b rest hs _ ih => exact HeaderSectionValid.safe b (rest ++ 13 :: 10 :: ys) hs ih


/-! ### 3.4 Theorems for `check_if_the_header_text_is_writable` -/

theorem checkHeaderTextWritable_iff_spec (text : List UInt8) :
    checkIfTheHeaderTextIsWritable text = true ↔ HeaderTextWritableSpec text := by
  unfold checkIfTheHeaderTextIsWritable HeaderTextWritableSpec
  rw [Bool.not_eq_true', list_any_eq_false_iff]
  constructor
  · intro h b hb
    have hbad := h b hb
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hbad
    have htab_or_nc : b = 9 ∨ asciiIsControl b = false := by
      rcases hbad with h1 | h2
      · left; exact h1
      · right; exact h2
    have hne13 : b ≠ 13 := by
      intro heq; subst heq
      rcases htab_or_nc with h1 | h2
      · cases h1
      · simp [asciiIsControl] at h2
    have hne10 : b ≠ 10 := by
      intro heq; subst heq
      rcases htab_or_nc with h1 | h2
      · cases h1
      · simp [asciiIsControl] at h2
    exact (not_asciiIsControl_and_ne_cr_lf_iff b).mp ⟨hne13, hne10, htab_or_nc⟩
  · intro h b hb
    have hok := isSafeHeaderByte_not_ctrl_or_tab (h b hb)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hok
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    exact hok

theorem checkHeaderTextWritable_rejects_crlf_nul_del (text : List UInt8) (b : UInt8)
    (hb : b ∈ text) (hbad : b = 13 ∨ b = 10 ∨ b = 0 ∨ b = 127) :
    checkIfTheHeaderTextIsWritable text = false := by
  cases h : checkIfTheHeaderTextIsWritable text with
  | false => rfl
  | true =>
    have hspec := (checkHeaderTextWritable_iff_spec text).mp h b hb
    unfold isSafeHeaderByte at hspec
    rcases hbad with rfl | rfl | rfl | rfl <;> simp at hspec

theorem checkHeaderTextWritable_implies_headerSection (text : List UInt8)
    (h : checkIfTheHeaderTextIsWritable text = true) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte text = true := by
  have hspec := (checkHeaderTextWritable_iff_spec text).mp h
  apply (checkHeaderSection_iff_valid text).mpr
  induction text with
  | nil => exact HeaderSectionValid.nil
  | cons b rest ih =>
    have hrest_w : checkIfTheHeaderTextIsWritable rest = true :=
      (checkHeaderTextWritable_iff_spec rest).mpr (fun x hx => hspec x (List.mem_cons_of_mem b hx))
    exact HeaderSectionValid.safe b rest (hspec b List.mem_cons_self)
      (ih hrest_w (fun x hx => hspec x (List.mem_cons_of_mem b hx)))

theorem checkHeaderTextWritable_append {xs ys : List UInt8}
    (hxs : checkIfTheHeaderTextIsWritable xs = true)
    (hys : checkIfTheHeaderTextIsWritable ys = true) :
    checkIfTheHeaderTextIsWritable (xs ++ ys) = true := by
  have hx := (checkHeaderTextWritable_iff_spec xs).mp hxs
  have hy := (checkHeaderTextWritable_iff_spec ys).mp hys
  apply (checkHeaderTextWritable_iff_spec (xs ++ ys)).mpr
  intro b hb
  rcases List.mem_append.mp hb with h1 | h2
  · exact hx b h1
  · exact hy b h2


/-! ### 3.5 Theorems for `check_if_the_header_is_writable` -/

theorem checkHeaderWritable_iff_spec (name value : List UInt8) :
    checkIfTheHeaderIsWritable name value = true ↔ HeaderWritableSpec name value := by
  unfold checkIfTheHeaderIsWritable HeaderWritableSpec
  simp only [Bool.and_eq_true, checkIfTheTextIsAToken_iff_spec, checkHeaderTextWritable_iff_spec]

theorem checkHeaderWritable_rejects_colon_in_name (name value : List UInt8)
    (hcolon : (58 : UInt8) ∈ name) :
    checkIfTheHeaderIsWritable name value = false := by
  unfold checkIfTheHeaderIsWritable
  rw [checkIfTheTextIsAToken_rejects_delimiters name 58 hcolon (by decide)]
  rfl

theorem checkHeaderWritable_format_safe (name value : List UInt8)
    (h : checkIfTheHeaderIsWritable name value = true) :
    checkIfTheHeaderSectionCarriesNoStrayControlByte (formatHeaderLine name value) = true := by
  have hspec := (checkHeaderWritable_iff_spec name value).mp h
  have hname_text : checkIfTheHeaderTextIsWritable name = true := by
    apply (checkHeaderTextWritable_iff_spec name).mpr
    intro b hb
    have hv := (hspec.1.2 b hb).1
    unfold isVchar at hv
    right; left; omega
  have hval_text : checkIfTheHeaderTextIsWritable value = true :=
    (checkHeaderTextWritable_iff_spec value).mpr hspec.2
  have hsep : checkIfTheHeaderTextIsWritable [58, 32] = true := by decide
  have hleft : checkIfTheHeaderTextIsWritable (name ++ [58, 32] ++ value) = true :=
    checkHeaderTextWritable_append (checkHeaderTextWritable_append hname_text hsep) hval_text
  unfold formatHeaderLine
  rw [show name ++ [58, 32] ++ value ++ [13, 10] = (name ++ [58, 32] ++ value) ++ 13 :: 10 :: [] by
    simp [List.append_assoc]]
  exact checkHeaderSection_crlf_append (name ++ [58, 32] ++ value) []
    (checkHeaderTextWritable_implies_headerSection _ hleft) rfl

private theorem token_no_colon {name : List UInt8} (ht : TokenSpec name) :
    (58 : UInt8) ∉ name := by
  intro hmem
  have hdelim := (ht.2 58 hmem).2
  simp [isHttpDelimiterByte] at hdelim

private theorem split_at_first_colon {n1 n2 t1 t2 : List UInt8}
    (hn1 : (58 : UInt8) ∉ n1) (hn2 : (58 : UInt8) ∉ n2)
    (heq : n1 ++ (58 : UInt8) :: t1 = n2 ++ (58 : UInt8) :: t2) :
    n1 = n2 ∧ t1 = t2 := by
  induction n1 generalizing n2 with
  | nil =>
    cases n2 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons b2 rest2 =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso
      exact hn2 (heq.1 ▸ List.mem_cons_self)
  | cons b1 rest1 ih =>
    cases n2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exfalso
      exact hn1 (heq.1.symm ▸ List.mem_cons_self)
    | cons b2 rest2 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hrest := ih
        (fun h => hn1 (List.mem_cons_of_mem b1 h))
        (fun h => hn2 (List.mem_cons_of_mem b2 h))
        heq.2
      exact ⟨by rw [heq.1, hrest.1], hrest.2⟩

theorem checkHeaderWritable_format_injective (n1 v1 n2 v2 : List UInt8)
    (h1 : checkIfTheHeaderIsWritable n1 v1 = true)
    (h2 : checkIfTheHeaderIsWritable n2 v2 = true)
    (heq : formatHeaderLine n1 v1 = formatHeaderLine n2 v2) :
    n1 = n2 ∧ v1 = v2 := by
  have hs1 := (checkHeaderWritable_iff_spec n1 v1).mp h1
  have hs2 := (checkHeaderWritable_iff_spec n2 v2).mp h2
  have hnc1 := token_no_colon hs1.1
  have hnc2 := token_no_colon hs2.1
  unfold formatHeaderLine at heq
  simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
  have ⟨hn, htail⟩ := split_at_first_colon hnc1 hnc2 heq
  simp only [List.cons.injEq, true_and] at htail
  have hv : v1 = v2 := List.append_cancel_right htail
  exact ⟨hn, hv⟩


/-! ### 3.6 Theorems for `check_if_the_header_is_framing` -/

private theorem asciiToUpper_eq_iff_asciiToLower_eq (a b : UInt8) :
    asciiToUpper a = asciiToUpper b ↔ asciiToLower a = asciiToLower b := by
  have ha : a.toNat < 256 := u8_lt_256 a
  have hb : b.toNat < 256 := u8_lt_256 b
  have hu : ∀ x : UInt8, (asciiToUpper x).toNat =
      if 97 ≤ x.toNat ∧ x.toNat ≤ 122 then x.toNat - 32 else x.toNat := by
    intro x
    have hx := u8_lt_256 x
    unfold asciiToUpper
    by_cases h : 97 ≤ x.toNat ∧ x.toNat ≤ 122
    · simp [h.1, h.2, Nat.mod_eq_of_lt (by omega : x.toNat - 32 < 256)]
    · have hcond : (97 ≤ x.toNat && x.toNat ≤ 122) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [hcond, h]
  have hl : ∀ x : UInt8, (asciiToLower x).toNat =
      if 65 ≤ x.toNat ∧ x.toNat ≤ 90 then x.toNat + 32 else x.toNat := by
    intro x
    have hx := u8_lt_256 x
    unfold asciiToLower
    by_cases h : 65 ≤ x.toNat ∧ x.toNat ≤ 90
    · simp [h.1, h.2, Nat.mod_eq_of_lt (by omega : x.toNat + 32 < 256)]
    · have hcond : (65 ≤ x.toNat && x.toNat ≤ 90) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      simp [hcond, h]
  constructor
  · intro h
    apply u8_eq_of_toNat_eq
    have h1 := congrArg UInt8.toNat h
    rw [hu a, hu b] at h1
    rw [hl a, hl b]
    split at h1 <;> split at h1 <;> split <;> split <;> omega
  · intro h
    apply u8_eq_of_toNat_eq
    have h1 := congrArg UInt8.toNat h
    rw [hl a, hl b] at h1
    rw [hu a, hu b]
    split at h1 <;> split at h1 <;> split <;> split <;> omega

private theorem asciiCompareIgnoreCase_eq_zero_iff (xs ys : List UInt8) :
    asciiCompareIgnoreCase xs ys = 0 ↔ xs.map asciiToLower = ys.map asciiToLower := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [asciiCompareIgnoreCase]
    | cons _ _ => simp [asciiCompareIgnoreCase]
  | cons x xs ih =>
    cases ys with
    | nil => simp [asciiCompareIgnoreCase]
    | cons y ys =>
      unfold asciiCompareIgnoreCase
      simp only [List.map_cons, List.cons.injEq]
      by_cases hlt : (asciiToUpper x).toNat < (asciiToUpper y).toNat
      · simp only [hlt, ↓reduceIte, show (-1 : Int) = 0 ↔ False by decide, false_iff, not_and]
        intro hl
        have hu := (asciiToUpper_eq_iff_asciiToLower_eq x y).mpr hl
        rw [hu] at hlt
        omega
      · by_cases hgt : (asciiToUpper y).toNat < (asciiToUpper x).toNat
        · simp only [hlt, hgt, ↓reduceIte, show (1 : Int) = 0 ↔ False by decide, false_iff, not_and]
          intro hl
          have hu := (asciiToUpper_eq_iff_asciiToLower_eq x y).mpr hl
          rw [hu] at hgt
          omega
        · have heq : asciiToUpper x = asciiToUpper y := u8_eq_of_toNat_eq (by omega)
          have hlo : asciiToLower x = asciiToLower y :=
            (asciiToUpper_eq_iff_asciiToLower_eq x y).mp heq
          simp only [hlt, hgt, ↓reduceIte]
          rw [ih ys]
          exact ⟨fun h => ⟨hlo, h⟩, fun ⟨_, h⟩ => h⟩

theorem checkHeaderFraming_iff_spec (name : List UInt8) :
    checkIfTheHeaderIsFraming name = true ↔ HeaderFramingSpec name := by
  unfold checkIfTheHeaderIsFraming HeaderFramingSpec
  have hcl : contentLengthBytes.map asciiToLower = contentLengthBytes := by decide
  have hte : transferEncodingBytes.map asciiToLower = transferEncodingBytes := by decide
  simp only [Bool.or_eq_true, beq_iff_eq, asciiCompareIgnoreCase_eq_zero_iff, hcl, hte]

theorem checkHeaderFraming_case_invariant (name : List UInt8) :
    checkIfTheHeaderIsFraming (name.map asciiToUpper) = checkIfTheHeaderIsFraming name ∧
    checkIfTheHeaderIsFraming (name.map asciiToLower) = checkIfTheHeaderIsFraming name := by
  have map_eq_upper : ∀ b : UInt8, asciiToLower (asciiToUpper b) = asciiToLower b := by
    have h :
        checkByteRange
          (fun b => asciiToLower (asciiToUpper b) == asciiToLower b) 8 0 = true := by
      decide
    exact fun b => beq_iff_eq.mp (forall_u8_of_checkByteRange h b)
  have map_eq_lower : ∀ b : UInt8, asciiToLower (asciiToLower b) = asciiToLower b := by
    have h :
        checkByteRange
          (fun b => asciiToLower (asciiToLower b) == asciiToLower b) 8 0 = true := by
      decide
    exact fun b => beq_iff_eq.mp (forall_u8_of_checkByteRange h b)
  have hu : (name.map asciiToUpper).map asciiToLower = name.map asciiToLower := by
    simp [List.map_map, Function.comp_def, map_eq_upper]
  have hl : (name.map asciiToLower).map asciiToLower = name.map asciiToLower := by
    simp [List.map_map, Function.comp_def, map_eq_lower]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [checkHeaderFraming_iff_spec, checkHeaderFraming_iff_spec]
    unfold HeaderFramingSpec
    rw [hu]
  · apply Bool.eq_iff_iff.mpr
    rw [checkHeaderFraming_iff_spec, checkHeaderFraming_iff_spec]
    unfold HeaderFramingSpec
    rw [hl]

private theorem tchar_of_toLower_in_framing (b c : UInt8)
    (hc : c ∈ contentLengthBytes ∨ c ∈ transferEncodingBytes)
    (heq : asciiToLower b = c) :
    isRfc9110Tchar b := by
  have h :
      checkByteRange
        (fun b =>
          if (contentLengthBytes.contains (asciiToLower b) ||
              transferEncodingBytes.contains (asciiToLower b))
          then isRfc9110TcharBool b
          else true) 8 0 = true := by
    decide
  have hb := forall_u8_of_checkByteRange h b
  have hmem :
      (contentLengthBytes.contains (asciiToLower b) ||
       transferEncodingBytes.contains (asciiToLower b)) = true := by
    rw [heq]
    rcases hc with h1 | h2
    · simp [h1]
    · simp [h2]
  simp only [hmem, ↓reduceIte] at hb
  exact (isRfc9110TcharBool_iff b).mp hb

theorem checkHeaderFraming_implies_token_and_length (name : List UInt8)
    (h : checkIfTheHeaderIsFraming name = true) :
    checkIfTheTextIsAToken name = true ∧ (name.length = 14 ∨ name.length = 17) := by
  have hspec := (checkHeaderFraming_iff_spec name).mp h
  have hlen : name.length = 14 ∨ name.length = 17 := by
    rcases hspec with hcl | hte
    · left
      have := congrArg List.length hcl
      simpa [contentLengthBytes] using this
    · right
      have := congrArg List.length hte
      simpa [transferEncodingBytes] using this
  have htok : checkIfTheTextIsAToken name = true := by
    apply (checkIfTheTextIsAToken_iff_spec name).mpr
    constructor
    · intro hempty
      subst hempty
      simp at hlen
    · intro b hb
      rcases hspec with hcl | hte
      · have hmem : asciiToLower b ∈ contentLengthBytes := by
          rw [← hcl]
          exact List.mem_map_of_mem hb
        exact tchar_of_toLower_in_framing b (asciiToLower b) (Or.inl hmem) rfl
      · have hmem : asciiToLower b ∈ transferEncodingBytes := by
          rw [← hte]
          exact List.mem_map_of_mem hb
        exact tchar_of_toLower_in_framing b (asciiToLower b) (Or.inr hmem) rfl
  exact ⟨htok, hlen⟩

theorem asciiCompareIgnoreCase_bounds_refl_antisym (xs ys : List UInt8) :
    (asciiCompareIgnoreCase xs ys = -1 ∨
     asciiCompareIgnoreCase xs ys = 0 ∨
     asciiCompareIgnoreCase xs ys = 1) ∧
    asciiCompareIgnoreCase xs xs = 0 ∧
    asciiCompareIgnoreCase xs ys = - asciiCompareIgnoreCase ys xs := by
  have hbounds : ∀ a b : List UInt8,
      asciiCompareIgnoreCase a b = -1 ∨
      asciiCompareIgnoreCase a b = 0 ∨
      asciiCompareIgnoreCase a b = 1 := by
    intro a
    induction a with
    | nil =>
      intro b
      cases b <;> simp [asciiCompareIgnoreCase]
    | cons x xs ih =>
      intro b
      cases b with
      | nil => simp [asciiCompareIgnoreCase]
      | cons y ys =>
        unfold asciiCompareIgnoreCase
        by_cases h1 : (asciiToUpper x).toNat < (asciiToUpper y).toNat
        · simp [h1]
        · by_cases h2 : (asciiToUpper y).toNat < (asciiToUpper x).toNat
          · simp [h1, h2]
          · simp [h1, h2]
            exact ih ys
  have hrefl : asciiCompareIgnoreCase xs xs = 0 := by
    exact (asciiCompareIgnoreCase_eq_zero_iff xs xs).mpr rfl
  have hanti : ∀ a b : List UInt8,
      asciiCompareIgnoreCase a b = - asciiCompareIgnoreCase b a := by
    intro a
    induction a with
    | nil =>
      intro b
      cases b <;> simp [asciiCompareIgnoreCase]
    | cons x xs ih =>
      intro b
      cases b with
      | nil => simp [asciiCompareIgnoreCase]
      | cons y ys =>
        unfold asciiCompareIgnoreCase
        by_cases h1 : (asciiToUpper x).toNat < (asciiToUpper y).toNat
        · have h2 : ¬ ((asciiToUpper y).toNat < (asciiToUpper x).toNat) := by omega
          simp [h1, h2]
        · by_cases h2 : (asciiToUpper y).toNat < (asciiToUpper x).toNat
          · simp [h1, h2]
          · simp [h1, h2]
            exact ih ys
  exact ⟨hbounds xs ys, hrefl, hanti xs ys⟩


/-! ## 4. Conformance Test Vectors (curated adversarial + bounded exhaustive) -/

structure BytesCase where
  inputBytes : List UInt8
  expected : Bool

structure HeaderCase where
  nameBytes : List UInt8
  valueBytes : List UInt8
  expected : Bool

def wordsUpTo (alphabet : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    let shorter := wordsUpTo alphabet n
    [] :: (alphabet.flatMap (fun c => shorter.map (fun w => c :: w)))

def allBytes : List UInt8 :=
  (List.range 256).map UInt8.ofNat

def curatedTokenInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "GET"
  , bytesOf "POST"
  , bytesOf "DELETE"
  , bytesOf "Host"
  , bytesOf "Content-Length"
  , bytesOf "X-Custom_Header.1"
  , requestTokenSetBytes
  , bytesOf " "
  , bytesOf "\t"
  , bytesOf "a b"
  , bytesOf " host"
  , bytesOf "host "
  , bytesOf "a\tb"
  , [0]
  , [13]
  , [10]
  , [13, 10]
  , [31]
  , [127]
  , [128]
  , [255]
  , [99, 97, 102, 195, 169]
  , bytesOf "a\"b"
  , bytesOf "a(b"
  , bytesOf "a)b"
  , bytesOf "a,b"
  , bytesOf "a/b"
  , bytesOf "a:b"
  , bytesOf "a;b"
  , bytesOf "a<b"
  , bytesOf "a=b"
  , bytesOf "a>b"
  , bytesOf "a?b"
  , bytesOf "a@b"
  , bytesOf "a[b"
  , bytesOf "a\\b"
  , bytesOf "a]b"
  , bytesOf "a{b"
  , bytesOf "a}b"
  , bytesOf "G(T"
  , bytesOf "Bad/Name"
  , bytesOf "Content-Length "
  , bytesOf "x-bad: injected"
  ]

def tokenVectors : List BytesCase :=
  let singleBytes := allBytes.map (fun b => [b])
  let smallAlphabet : List UInt8 := [97, 45, 58, 47, 32, 0, 128]
  let exhaustive := wordsUpTo smallAlphabet 2
  (curatedTokenInputs ++ singleBytes ++ exhaustive).map (fun xs =>
    { inputBytes := xs, expected := checkIfTheTextIsAToken xs })

def curatedTargetInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "a"
  , bytesOf "http://example.com/"
  , bytesOf "*"
  , bytesOf " /a"
  , bytesOf "/"
  , bytesOf "//"
  , bytesOf "/a"
  , bytesOf "/a/b/c"
  , bytesOf "/a?b=c"
  , bytesOf "/?"
  , bytesOf "/a?x=1&y=2"
  , bytesOf "/!"
  , bytesOf "/~"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12"
  , bytesOf "/a b"
  , bytesOf "/a "
  , bytesOf "/a\tb"
  , bytesOf "/a\rb"
  , bytesOf "/a\nb"
  , [47, 97, 0, 98]
  , [47, 97, 127, 98]
  , [47, 31]
  , [47, 128]
  , [47, 255]
  , [47, 99, 97, 102, 195, 169]
  ]

def targetVectors : List BytesCase :=
  let singleBytes := allBytes.map (fun b => [b])
  let slashPlusByte := allBytes.map (fun b => [47, b])
  (curatedTargetInputs ++ singleBytes ++ slashPlusByte).map (fun xs =>
    { inputBytes := xs, expected := checkTargetPrintable xs })

def curatedHeaderSectionInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "\t"
  , bytesOf " "
  , bytesOf "~"
  , bytesOf "\r\n"
  , bytesOf "\r\n\r\n"
  , bytesOf "Host: a\r\nX-B: c\t d\r\n\r\n"
  , [97, 128, 255, 98, 13, 10]
  , [13]
  , bytesOf "a\r"
  , bytesOf "a\rb"
  , bytesOf "\r\r\n"
  , bytesOf "a\r\t"
  , [10]
  , bytesOf "a\n"
  , bytesOf "\n\r"
  , bytesOf "\r\n\n"
  , bytesOf "\t\n"
  , [0]
  , [97, 0, 98]
  , [1]
  , [8]
  , [11]
  , [12]
  , [14]
  , [31]
  , [127]
  , [97, 127, 13, 10]
  , [128]
  , [255]
  ]

def headerSectionVectors : List BytesCase :=
  let smallAlphabet : List UInt8 := [97, 9, 13, 10, 0, 128]
  let exhaustive := wordsUpTo smallAlphabet 3
  (curatedHeaderSectionInputs ++ exhaustive).map (fun xs =>
    { inputBytes := xs, expected := checkIfTheHeaderSectionCarriesNoStrayControlByte xs })

def curatedHeaderTextInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "hello"
  , bytesOf "a\tb"
  , bytesOf "a b"
  , bytesOf "~"
  , [128, 255]
  , [99, 97, 102, 195, 169]
  , [13]
  , [10]
  , bytesOf "\r\n"
  , bytesOf "a\r\nb"
  , bytesOf "a\rb"
  , bytesOf "a\nb"
  , [0]
  , [98, 97, 100, 0, 118, 97, 108]
  , [1]
  , [8]
  , [11]
  , [12]
  , [31]
  , [127]
  ]

def headerTextWritableVectors : List BytesCase :=
  let singleBytes := allBytes.map (fun b => [b])
  (curatedHeaderTextInputs ++ singleBytes).map (fun xs =>
    { inputBytes := xs, expected := checkIfTheHeaderTextIsWritable xs })

def headerWritableVectors : List HeaderCase :=
  let names : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "x-test"
    , bytesOf "X_1"
    , bytesOf "content-length"
    , bytesOf "bad name"
    , bytesOf "bad:name"
    , bytesOf "x\r\n"
    , [120, 0]
    , bytesOf ":"
    ]
  let vals : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "ok"
    , bytesOf "a\tb"
    , [128]
    , bytesOf "bad\r\n"
    , bytesOf "bad\r"
    , bytesOf "bad\n"
    , [98, 97, 100, 0]
    , [98, 97, 100, 127]
    ]
  names.flatMap (fun n =>
    vals.map (fun v =>
      { nameBytes := n, valueBytes := v, expected := checkIfTheHeaderIsWritable n v }))

def mutateAt (xs : List UInt8) (idx : Nat) (f : UInt8 → UInt8) : List UInt8 :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => f x :: rest
  | x :: rest, k + 1 => x :: mutateAt rest k f

def headerFramingVectors : List BytesCase :=
  let curated : List (List UInt8) :=
    [ bytesOf ""
    , bytesOf "content-length"
    , bytesOf "CONTENT-LENGTH"
    , bytesOf "Content-Length"
    , bytesOf "cOnTeNt-LeNgTh"
    , bytesOf "transfer-encoding"
    , bytesOf "TRANSFER-ENCODING"
    , bytesOf "Transfer-Encoding"
    , bytesOf "tRaNsFeR-eNcOdInG"
    , bytesOf "content-lengt"
    , bytesOf "content-lengths"
    , bytesOf "content-length "
    , bytesOf " content-length"
    , bytesOf "content_length"
    , bytesOf "x-content-length"
    , bytesOf "transfer-encodin"
    , bytesOf "transfer-encodings"
    , bytesOf "transfer-encoding:"
    , bytesOf "transfer_encoding"
    , bytesOf "te"
    , bytesOf "connection"
    , bytesOf "host"
    , bytesOf "content-type"
    , [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 0]
    , bytesOf "content\rlength"
    , [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 232]
    ]
  let clUpperMut := (List.range contentLengthBytes.length).map (fun i =>
    mutateAt contentLengthBytes i asciiToUpper)
  let clBadMut := (List.range contentLengthBytes.length).map (fun i =>
    mutateAt contentLengthBytes i (fun _ => 120))
  let teUpperMut := (List.range transferEncodingBytes.length).map (fun i =>
    mutateAt transferEncodingBytes i asciiToUpper)
  let teBadMut := (List.range transferEncodingBytes.length).map (fun i =>
    mutateAt transferEncodingBytes i (fun _ => 120))
  (curated ++ clUpperMut ++ clBadMut ++ teUpperMut ++ teBadMut).map (fun xs =>
    { inputBytes := xs, expected := checkIfTheHeaderIsFraming xs })


/-! ## 5. Generated C3 Conformance Test Suite -/

private def renderBytesCase (c : BytesCase) : String :=
  "\t{ .input_bytes = " ++ c3Bytes c.inputBytes ++ ", .expected = " ++ c3Bool c.expected ++ " }"

private def renderHeaderCase (c : HeaderCase) : String :=
  "\t{ .name = " ++ c3Bytes c.nameBytes ++
  ", .header_value = " ++ c3Bytes c.valueBytes ++
  ", .expected = " ++ c3Bool c.expected ++ " }"

private def renderBytesTable (name : String) (cases : List BytesCase) : String :=
  "const LeanTokensBytesCase[*] " ++ name ++ " = {\n" ++
  String.intercalate ",\n" (cases.map renderBytesCase) ++
  "\n};\n"

private def renderHeaderTable (name : String) (cases : List HeaderCase) : String :=
  "const LeanTokensHeaderCase[*] " ++ name ++ " = {\n" ++
  String.intercalate ",\n" (cases.map renderHeaderCase) ++
  "\n};\n"

def generatedC3Source : String :=
  String.intercalate "\n"
    [ "module foundation::http;"
    , ""
    , "struct LeanTokensBytesCase"
    , "{"
    , "\tString input_bytes;"
    , "\tbool expected;"
    , "}"
    , ""
    , "struct LeanTokensHeaderCase"
    , "{"
    , "\tString name;"
    , "\tString header_value;"
    , "\tbool expected;"
    , "}"
    , ""
    , renderBytesTable "LEAN_TOKENS_TOKEN_CASES" tokenVectors
    , renderBytesTable "LEAN_TOKENS_TARGET_CASES" targetVectors
    , renderBytesTable "LEAN_TOKENS_HEADER_SECTION_CASES" headerSectionVectors
    , renderBytesTable "LEAN_TOKENS_HEADER_TEXT_CASES" headerTextWritableVectors
    , renderHeaderTable "LEAN_TOKENS_HEADER_CASES" headerWritableVectors
    , renderBytesTable "LEAN_TOKENS_FRAMING_CASES" headerFramingVectors
    , "fn void lean_tokens_checks_token_text() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_TOKEN_CASES)"
    , "\t{"
    , "\t\tbool actual = check_if_the_text_is_a_token(test_case.input_bytes);"
    , "\t\tassert(actual == test_case.expected, \"token vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokens_checks_target_printable() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_TARGET_CASES)"
    , "\t{"
    , "\t\tRequest request;"
    , "\t\tbool actual = parse_the_request_target(&request, test_case.input_bytes);"
    , "\t\tassert(actual == test_case.expected, \"target printable vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokens_checks_header_section_control_bytes() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_HEADER_SECTION_CASES)"
    , "\t{"
    , "\t\tbool actual = check_if_the_header_section_carries_no_stray_control_byte(test_case.input_bytes);"
    , "\t\tassert(actual == test_case.expected, \"header section vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokens_checks_header_text_writable() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_HEADER_TEXT_CASES)"
    , "\t{"
    , "\t\tbool actual = check_if_the_header_text_is_writable(test_case.input_bytes);"
    , "\t\tassert(actual == test_case.expected, \"header text writable vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokens_checks_header_writable() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_HEADER_CASES)"
    , "\t{"
    , "\t\tbool actual = check_if_the_header_is_writable(test_case.name, test_case.header_value);"
    , "\t\tassert(actual == test_case.expected, \"header writable vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_tokens_checks_header_framing() @test"
    , "{"
    , "\tforeach (index, test_case : LEAN_TOKENS_FRAMING_CASES)"
    , "\t{"
    , "\t\tbool actual = check_if_the_header_is_framing(test_case.input_bytes);"
    , "\t\tassert(actual == test_case.expected, \"header framing vector %d mismatch\", index);"
    , "\t}"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_tokens_conformance_test.c3", generatedC3Source)]

end HttpServerSpec.Tokens
