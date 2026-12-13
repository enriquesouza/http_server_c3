import HttpServerSpec.Emit

namespace HttpServerSpec.Negotiation

-- ============================================================
-- 1. Byte-level primitives (matching std::core::ascii & string)
-- ============================================================

def isDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

def isXDigit (b : UInt8) : Bool :=
  isDigit b || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

def fromHex (b : UInt8) : UInt8 :=
  if 48 ≤ b && b ≤ 57 then b - 48
  else if 65 ≤ b && b ≤ 70 then b - 55
  else if 97 ≤ b && b ≤ 102 then b - 87
  else 255

def toUpper (b : UInt8) : UInt8 :=
  if 97 ≤ b && b ≤ 122 then b - 32 else b

def isOws (b : UInt8) : Bool :=
  b == 32 || b == 9

def trimOws (bs : List UInt8) : List UInt8 :=
  ((bs.dropWhile isOws).reverse.dropWhile isOws).reverse

def eqIgnoreCase (a b : List UInt8) : Bool :=
  a.map toUpper == b.map toUpper

def splitByteAux (sep : UInt8) (acc : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [acc.reverse]
  | b :: rest =>
    if b == sep then acc.reverse :: splitByteAux sep [] rest
    else splitByteAux sep (b :: acc) rest

def splitByte (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  splitByteAux sep [] bs

def tokenizeAllSkipLastAux (sep : UInt8) (acc : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [acc.reverse]
  | [b] => if b == sep then [acc.reverse] else [(b :: acc).reverse]
  | b :: rest =>
    if b == sep then acc.reverse :: tokenizeAllSkipLastAux sep [] rest
    else tokenizeAllSkipLastAux sep (b :: acc) rest

def tokenizeAllSkipLast (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  match bs with
  | [] => []
  | _ => tokenizeAllSkipLastAux sep [] bs

def splitFirstByteAux (sep : UInt8) (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if b == sep then some (acc.reverse, rest)
    else splitFirstByteAux sep (b :: acc) rest

def splitFirstByte (sep : UInt8) (bs : List UInt8) : Option (List UInt8 × List UInt8) :=
  splitFirstByteAux sep [] bs

-- ============================================================
-- 2. Exact Decimal Value (avoiding opaque Float in proofs)
-- ============================================================

structure DecVal where
  num : Nat
  fracDigits : Nat
  deriving DecidableEq, Repr

def decValLe (a b : DecVal) : Bool :=
  a.num * (10 ^ b.fracDigits) ≤ b.num * (10 ^ a.fracDigits)

def decValMax (a b : DecVal) : DecVal :=
  if decValLe a b then b else a

def decValPos (a : DecVal) : Bool :=
  a.num > 0

-- ============================================================
-- 3. Executable Models (mirroring C3 byte for byte)
-- ============================================================

-- 3.1 src/response.c3: read_the_quality_value (strict RFC 9110 qvalue)
def readQualityValue (bs : List UInt8) : Option DecVal :=
  match bs with
  | [48] => some { num := 0, fracDigits := 0 }
  | 48 :: 46 :: frac =>
    if frac.length ≤ 3 && frac.all isDigit then
      some { num := frac.foldl (fun acc b => acc * 10 + (b - 48).toNat) 0, fracDigits := frac.length }
    else none
  | [49] => some { num := 1, fracDigits := 0 }
  | 49 :: 46 :: frac =>
    if frac.length ≤ 3 && frac.all (fun b => b == 48) then
      some { num := 10 ^ frac.length, fracDigits := frac.length }
    else none
  | _ => none

-- 3.2 src/response.c3: check_if_the_accepted_encoding_wants_the_coding
def parseParamQualityGo : List (List UInt8) → DecVal
  | [] => { num := 1, fracDigits := 0 }
  | p :: tail =>
    let tp := trimOws p
    match splitFirstByte 61 tp with
    | none => parseParamQualityGo tail
    | some (kBytes, vBytes) =>
      if eqIgnoreCase (trimOws kBytes) [113] then
        match readQualityValue (trimOws vBytes) with
        | some qv => qv
        | none => { num := 0, fracDigits := 0 }
      else
        parseParamQualityGo tail

def parseParamQuality : List (List UInt8) → DecVal
  | [] => { num := 1, fracDigits := 0 }
  | _ :: rest => parseParamQualityGo rest

def acceptEncodingStateLoop
    (wanted : List UInt8)
    (items : List (List UInt8))
    (hasWanted : Bool) (wantedQ : DecVal)
    (hasWild : Bool) (wildQ : DecVal) : Bool :=
  match items with
  | [] =>
    if hasWanted then decValPos wantedQ
    else hasWild && decValPos wildQ
  | coding :: rest =>
    let trimmed := trimOws coding
    if trimmed.isEmpty then
      acceptEncodingStateLoop wanted rest hasWanted wantedQ hasWild wildQ
    else
      let params := splitByte 59 trimmed
      let codingName := trimOws (params.headD [])
      let isWanted := eqIgnoreCase codingName wanted
      let isWild := codingName == [42]
      let qv := parseParamQuality params
      if isWanted then
        acceptEncodingStateLoop wanted rest true (decValMax qv wantedQ) hasWild wildQ
      else if isWild then
        acceptEncodingStateLoop wanted rest hasWanted wantedQ true (decValMax qv wildQ)
      else
        acceptEncodingStateLoop wanted rest hasWanted wantedQ hasWild wildQ

def checkAcceptedEncodingWantsCoding (acceptedEncoding wantedCoding : List UInt8) : Bool :=
  if acceptedEncoding.isEmpty then false
  else
    acceptEncodingStateLoop
      wantedCoding
      (splitByte 44 acceptedEncoding)
      false { num := 0, fracDigits := 0 }
      false { num := 0, fracDigits := 0 }

-- 3.3 src/request.c3: check_if_the_list_carries_the_token
def checkListCarriesTokenLoop (members : List (List UInt8)) (token : List UInt8) : Bool :=
  match members with
  | [] => false
  | m :: rest =>
    if eqIgnoreCase (trimOws m) token then true
    else checkListCarriesTokenLoop rest token

def checkListCarriesToken (commas token : List UInt8) : Bool :=
  checkListCarriesTokenLoop (splitByte 44 commas) token

-- 3.4 src/request.c3: decide_keep_alive
inductive HttpVersion where
  | http10
  | http11
  deriving DecidableEq, Repr

structure HeaderPair where
  name : List UInt8
  value : List UInt8
  deriving DecidableEq, Repr

def getHeader (headers : List HeaderPair) (name : List UInt8) : List UInt8 :=
  match headers with
  | [] => []
  | h :: rest =>
    if eqIgnoreCase h.name name then h.value else getHeader rest name

def tokClose : List UInt8 := [99, 108, 111, 115, 101]
def tokKeepAlive : List UInt8 := [107, 101, 101, 112, 45, 97, 108, 105, 118, 101]
def hdrConnection : List UInt8 := [99, 111, 110, 110, 101, 99, 116, 105, 111, 110]

def decideKeepAlive (ver : HttpVersion) (headers : List HeaderPair) : Bool :=
  let conns := (headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)
  if conns.any (fun c => checkListCarriesToken c tokClose) then false
  else if conns.any (fun c => checkListCarriesToken c tokKeepAlive) then true
  else ver == HttpVersion.http11

-- 3.5 src/request.c3: decode_the_form_text_span
def urlDecodeQueryAux : List UInt8 → Option (List UInt8)
  | [] => some []
  | 37 :: h1 :: h2 :: rest =>
    if isXDigit h1 && isXDigit h2 then
      let decoded := (fromHex h1 <<< 4) ||| fromHex h2
      match urlDecodeQueryAux rest with
      | some tail => some (decoded :: tail)
      | none => none
    else none
  | 37 :: _ => none
  | 43 :: rest =>
    match urlDecodeQueryAux rest with
    | some tail => some (32 :: tail)
    | none => none
  | b :: rest =>
    match urlDecodeQueryAux rest with
    | some tail => some (b :: tail)
    | none => none

def decodeFormTextSpan (span : List UInt8) : List UInt8 :=
  if span.isEmpty then []
  else (urlDecodeQueryAux span).getD []

-- 3.6 src/request.c3: get_the_query_value
structure QueryPair where
  name : List UInt8
  value : List UInt8
  deriving DecidableEq, Repr

def parseQueryPair (rawPair : List UInt8) : QueryPair :=
  match splitFirstByte 61 rawPair with
  | some (rawName, rawVal) =>
    { name := decodeFormTextSpan rawName, value := decodeFormTextSpan rawVal }
  | none =>
    { name := decodeFormTextSpan rawPair, value := [] }

def decodeQueryPairs (rawQuery : List UInt8) : List QueryPair :=
  if rawQuery.isEmpty then []
  else (tokenizeAllSkipLast 38 rawQuery).map parseQueryPair

def lookupFirstQueryPair (pairs : List QueryPair) (name : List UInt8) : Option (List UInt8) :=
  match pairs with
  | [] => none
  | p :: rest =>
    if p.name == name then some p.value
    else lookupFirstQueryPair rest name

def getQueryValue (reqQuery : Option (List UInt8)) (name : List UInt8) : Option (List UInt8) :=
  match reqQuery with
  | none => none
  | some rawQuery => lookupFirstQueryPair (decodeQueryPairs rawQuery) name

-- 3.7 src/pagination.c3: keep_the_result_limit_within_range
def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807
def isInt64 (x : Int) : Prop := int64Min ≤ x ∧ x ≤ int64Max

def keepLimitWithinRange (requestedLimit : Option Int) (defaultLimit maximumLimit : Int) : Int :=
  let ceilingLimit := max maximumLimit 1
  let chosenLimit := requestedLimit.getD defaultLimit
  max 1 (min chosenLimit ceilingLimit)

-- 3.8 src/pagination.c3: check_if_there_are_more_results
def checkMoreResults (fetchedCount limit : Int) : Bool :=
  decide (fetchedCount > limit)

-- ============================================================
-- 4. Declarative Specifications (independent of model loops)
-- ============================================================

-- 4.1 Quality value: C3 accepted grammar & strict RFC 9110 qvalue grammar
def isQualityToken (bs : List UInt8) : Bool :=
  !bs.isEmpty &&
  bs.all (fun b => isDigit b || b == 46) &&
  bs.count 46 ≤ 1 &&
  bs.any isDigit

def isRfcQValue (bs : List UInt8) : Bool :=
  match bs with
  | [48] => true
  | 48 :: 46 :: frac => frac.length ≤ 3 && frac.all isDigit
  | [49] => true
  | 49 :: 46 :: frac => frac.length ≤ 3 && frac.all (fun b => b == 48)
  | _ => false

-- 4.2 Accept-Encoding declarative spec
def nonEmptyCodings (hdr : List UInt8) : List (List UInt8) :=
  ((splitByte 44 hdr).map trimOws).filter (fun c => !c.isEmpty)

def codingNameOf (c : List UInt8) : List UInt8 :=
  trimOws ((splitByte 59 c).headD [])

def extractValidQ (p : List UInt8) : Option DecVal :=
  match splitFirstByte 61 (trimOws p) with
  | some (k, v) =>
    if eqIgnoreCase (trimOws k) [113] then
      some ((readQualityValue (trimOws v)).getD { num := 0, fracDigits := 0 })
    else none
  | none => none

def specCodingQuality (c : List UInt8) : DecVal :=
  (((splitByte 59 c).drop 1).findSome? extractValidQ).getD { num := 1, fracDigits := 0 }

def specWantsCoding (hdr wanted : List UInt8) : Bool :=
  let entries := nonEmptyCodings hdr
  let explicit := entries.filter (fun c => eqIgnoreCase (codingNameOf c) wanted)
  let wildcards := entries.filter (fun c => codingNameOf c == [42] && !eqIgnoreCase (codingNameOf c) wanted)
  if !explicit.isEmpty then
    explicit.any (fun c => decValPos (specCodingQuality c))
  else
    wildcards.any (fun c => decValPos (specCodingQuality c))

-- 4.3 Token list declarative spec
def specListCarriesToken (commas token : List UInt8) : Bool :=
  (splitByte 44 commas).any (fun m => eqIgnoreCase (trimOws m) token)

-- 4.4 Keep-Alive RFC 9112 declarative spec
def allConnectionHeaders (headers : List HeaderPair) : List (List UInt8) :=
  (headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)

def HasConnectionToken (headers : List HeaderPair) (token : List UInt8) : Prop :=
  ∃ h ∈ headers, eqIgnoreCase h.name hdrConnection = true ∧ checkListCarriesToken h.value token = true

def RfcKeepAliveSpec (ver : HttpVersion) (headers : List HeaderPair) (keepAlive : Bool) : Prop :=
  (HasConnectionToken headers tokClose → keepAlive = false) ∧
  (¬ HasConnectionToken headers tokClose → HasConnectionToken headers tokKeepAlive → keepAlive = true) ∧
  (¬ HasConnectionToken headers tokClose → ¬ HasConnectionToken headers tokKeepAlive →
    keepAlive = (ver == HttpVersion.http11))

-- 4.5 Form encoding / decoding declarative spec
def hexUpperDigit (n : UInt8) : UInt8 :=
  if n < 10 then 48 + n else 55 + n

def isUnreservedFormByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) ||
  b == 45 || b == 95 || b == 46 || b == 126

def formEncodeQuery : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if b == 32 then 43 :: formEncodeQuery rest
    else if isUnreservedFormByte b then b :: formEncodeQuery rest
    else 37 :: hexUpperDigit (b >>> 4) :: hexUpperDigit (b &&& 0x0f) :: formEncodeQuery rest

-- 4.6 Query lookup declarative spec
def specQueryValue (reqQuery : Option (List UInt8)) (name : List UInt8) : Option (List UInt8) :=
  match reqQuery with
  | none => none
  | some raw =>
    (((tokenizeAllSkipLast 38 raw).map parseQueryPair).find? (fun p => p.name == name)).map (fun p => p.value)

-- 4.7 Pagination clamping declarative spec
def specClampedLimit (requestedLimit : Option Int) (defaultLimit maximumLimit : Int) : Int :=
  let ceil := if maximumLimit ≥ 1 then maximumLimit else 1
  let raw := match requestedLimit with | some v => v | none => defaultLimit
  if raw < 1 then 1 else if raw > ceil then ceil else raw

-- ============================================================
-- 5. Auxiliary Lemmas
-- ============================================================

theorem toUpper_idem (b : UInt8) : toUpper (toUpper b) = toUpper b := by
  revert b
  decide

theorem eqIgnoreCase_refl (a : List UInt8) : eqIgnoreCase a a = true := by
  simp [eqIgnoreCase]

theorem eqIgnoreCase_symm {a b : List UInt8} :
    eqIgnoreCase a b = true → eqIgnoreCase b a = true := by
  intro h
  simp [eqIgnoreCase] at h ⊢
  exact h.symm

theorem eqIgnoreCase_trans {a b c : List UInt8} :
    eqIgnoreCase a b = true → eqIgnoreCase b c = true → eqIgnoreCase a c = true := by
  intro hab hbc
  simp [eqIgnoreCase] at hab hbc ⊢
  exact hab.trans hbc

theorem trimOws_nil : trimOws [] = [] := rfl

theorem decValPos_max (a b : DecVal) :
    decValPos (decValMax a b) = (decValPos a || decValPos b) := by
  unfold decValMax decValLe decValPos
  have hpowB : 0 < 10 ^ b.fracDigits := Nat.pow_pos (by decide)
  by_cases hle : a.num * 10 ^ b.fracDigits ≤ b.num * 10 ^ a.fracDigits
  · simp only [hle, ↓reduceIte, decide_eq_true_eq]
    cases ha : a.num with
    | zero => simp
    | succ k =>
      have hpos : 0 < (k + 1) * 10 ^ b.fracDigits := Nat.mul_pos (Nat.succ_pos k) hpowB
      have hmul : 0 < b.num * 10 ^ a.fracDigits := Nat.lt_of_lt_of_le (by simpa [ha] using hpos) hle
      have hb : 0 < b.num := by
        cases hb0 : b.num with
        | zero => simp [hb0] at hmul
        | succ _ => exact Nat.succ_pos _
      simp [hb]
  · simp only [hle, ↓reduceIte, decide_eq_true_eq]
    have hgt : b.num * 10 ^ a.fracDigits < a.num * 10 ^ b.fracDigits := Nat.lt_of_not_ge hle
    have ha : 0 < a.num := by
      cases ha0 : a.num with
      | zero => simp [ha0] at hgt
      | succ _ => exact Nat.succ_pos _
    simp [ha]

theorem splitByteAux_append (sep : UInt8) (acc a b : List UInt8) :
    splitByteAux sep acc (a ++ sep :: b) = splitByteAux sep acc a ++ splitByte sep b := by
  induction a generalizing acc with
  | nil =>
    simp [splitByteAux, splitByte]
  | cons x xs ih =>
    simp only [List.cons_append, splitByteAux]
    split
    · simp [ih []]
    · exact ih (x :: acc)

theorem splitByte_append_sep (sep : UInt8) (a b : List UInt8) :
    splitByte sep (a ++ sep :: b) = splitByte sep a ++ splitByte sep b :=
  splitByteAux_append sep [] a b

theorem splitByteAux_no_sep (sep : UInt8) (acc bs : List UInt8)
    (h : sep ∉ bs) : splitByteAux sep acc bs = [acc.reverse ++ bs] := by
  induction bs generalizing acc with
  | nil => simp [splitByteAux]
  | cons x xs ih =>
    have hne : x ≠ sep := fun hEq => h (hEq ▸ List.Mem.head _)
    have hrest : sep ∉ xs := fun hm => h (List.Mem.tail _ hm)
    simp only [splitByteAux, beq_iff_eq, hne, ↓reduceIte]
    rw [ih (x :: acc) hrest]
    simp [List.reverse_cons]

theorem trimOws_no_ows (bs : List UInt8) (h : ∀ b ∈ bs, isOws b = false) :
    trimOws bs = bs := by
  unfold trimOws
  have h1 : bs.dropWhile isOws = bs := by
    cases bs with
    | nil => rfl
    | cons x xs =>
      have hx : isOws x = false := h x (List.Mem.head _)
      simp [List.dropWhile, hx]
  rw [h1]
  have h2 : bs.reverse.dropWhile isOws = bs.reverse := by
    cases hrev : bs.reverse with
    | nil => rfl
    | cons y ys =>
      have hyMem : y ∈ bs := by
        rw [← List.mem_reverse, hrev]
        exact List.Mem.head _
      have hy : isOws y = false := h y hyMem
      simp [List.dropWhile, hy]
  rw [h2, List.reverse_reverse]

-- ============================================================
-- 6. Theorems (at least 3 non-trivial theorems per function)
-- ============================================================

-- ------------------------------------------------------------
-- 6.1 read_the_quality_value theorems
-- ------------------------------------------------------------

private theorem digit_sub_48_le (x : UInt8) (hx : isDigit x = true) : (x - 48).toNat ≤ 9 := by
  revert x hx
  decide

private theorem digit_ne_46 (b : UInt8) (hd : isDigit b = true) : b ≠ 46 := by
  revert b hd
  decide

private theorem digit_sub_48_eq_zero (b : UInt8) (hd : isDigit b = true) : (b - 48).toNat = 0 ↔ b = 48 := by
  revert b hd
  decide

private theorem foldl_digit_lt_pow (xs : List UInt8) (acc : Nat)
    (hxs : xs.all isDigit = true) :
    xs.foldl (fun a b => a * 10 + (b - 48).toNat) acc < (acc + 1) * 10 ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    have hxBound : (x - 48).toNat ≤ 9 := digit_sub_48_le x hxs.1
    have hstep := ih (acc * 10 + (x - 48).toNat) hxs.2
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
    have hmul : (acc * 10 + (x - 48).toNat + 1) ≤ (acc + 1) * 10 := by omega
    have hpow : (acc * 10 + (x - 48).toNat + 1) * 10 ^ xs.length ≤ (acc + 1) * (10 ^ xs.length * 10) := by
      calc (acc * 10 + (x - 48).toNat + 1) * 10 ^ xs.length
          ≤ ((acc + 1) * 10) * 10 ^ xs.length := Nat.mul_le_mul_right _ hmul
        _ = (acc + 1) * (10 ^ xs.length * 10) := by rw [Nat.mul_assoc, Nat.mul_comm 10 (10 ^ xs.length)]
    omega

private theorem foldl_digit_eq_zero_iff (xs : List UInt8) (acc : Nat)
    (hxs : xs.all isDigit = true) :
    xs.foldl (fun a b => a * 10 + (b - 48).toNat) acc = 0 ↔ acc = 0 ∧ ∀ b ∈ xs, b = 48 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hxs
    have hdig0 := digit_sub_48_eq_zero x hxs.1
    simp only [List.foldl_cons]
    rw [ih _ hxs.2]
    constructor
    · rintro ⟨hcalc, hrest⟩
      have hacc : acc = 0 := by cases acc <;> simp at hcalc <;> rfl
      have hxb : x = 48 := hdig0.mp (by subst hacc; simpa using hcalc)
      refine ⟨hacc, ?_⟩
      intro y hy
      cases hy with
      | head => exact hxb
      | tail _ hm => exact hrest y hm
    · rintro ⟨hacc, hall⟩
      have hxb : x = 48 := hall x (List.Mem.head _)
      have hx0 : (x - 48).toNat = 0 := hdig0.mpr hxb
      refine ⟨by omega, fun y hy => hall y (List.Mem.tail _ hy)⟩

theorem readQualityValue_sound_complete (bs : List UInt8) :
    (readQualityValue bs).isSome = isRfcQValue bs := by
  unfold readQualityValue isRfcQValue
  cases bs with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | nil =>
      by_cases hb0 : b = 48
      · subst hb0; rfl
      · by_cases hb1 : b = 49
        · subst hb1; rfl
        · simp [hb0, hb1]
    | cons c cs =>
      by_cases hc : c = 46
      · subst hc
        by_cases hb0 : b = 48
        · subst hb0
          by_cases hcond : (cs.length ≤ 3 && cs.all isDigit) = true <;> simp [hcond]
        · by_cases hb1 : b = 49
          · subst hb1
            by_cases hcond : (cs.length ≤ 3 && cs.all (fun x => x == 48)) = true <;> simp [hcond]
          · simp [hb0, hb1]
      · simp [hc]

theorem readQualityValue_rfc_sound (bs : List UInt8) (h : isRfcQValue bs = true) :
    ∃ v, readQualityValue bs = some v ∧ decValLe v { num := 1, fracDigits := 0 } = true := by
  unfold readQualityValue isRfcQValue at *
  cases bs with
  | nil => simp at h
  | cons b rest =>
    cases rest with
    | nil =>
      by_cases hb0 : b = 48
      · subst hb0; exact ⟨{ num := 0, fracDigits := 0 }, rfl, by decide⟩
      · by_cases hb1 : b = 49
        · subst hb1; exact ⟨{ num := 1, fracDigits := 0 }, rfl, by decide⟩
        · simp [hb0, hb1] at h
    | cons c cs =>
      by_cases hc : c = 46
      · subst hc
        by_cases hb0 : b = 48
        · subst hb0
          simp only [Bool.and_eq_true] at h
          simp only [h.1, h.2, Bool.and_self, ↓reduceIte]
          have hlt := foldl_digit_lt_pow cs 0 h.2
          refine ⟨_, rfl, ?_⟩
          simp [decValLe]
          omega
        · by_cases hb1 : b = 49
          · subst hb1
            simp only [Bool.and_eq_true] at h
            simp only [h.1, h.2, Bool.and_self, ↓reduceIte]
            refine ⟨_, rfl, ?_⟩
            simp [decValLe]
          · simp [hb0, hb1] at h
      · simp [hc] at h

theorem readQualityValue_zero_iff (bs : List UInt8) (v : DecVal) (h : readQualityValue bs = some v) :
    v.num = 0 ↔ ∀ b ∈ bs, b = 48 ∨ b = 46 := by
  unfold readQualityValue at h
  cases bs with
  | nil => simp at h
  | cons b rest =>
    cases rest with
    | nil =>
      by_cases hb0 : b = 48
      · subst hb0; simp at h; subst h; simp
      · by_cases hb1 : b = 49
        · subst hb1; simp at h; subst h; simp
        · simp [hb0, hb1] at h
    | cons c cs =>
      by_cases hc : c = 46
      · subst hc
        by_cases hb0 : b = 48
        · subst hb0
          by_cases hcond : (cs.length ≤ 3 && cs.all isDigit) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true] at hcond
            rw [foldl_digit_eq_zero_iff cs 0 hcond.2]
            have hDigs := List.all_eq_true.mp hcond.2
            constructor
            · intro hAll48 a ha
              rcases List.mem_cons.mp ha with rfl | ha1
              · simp
              · rcases List.mem_cons.mp ha1 with rfl | haCs
                · simp
                · exact Or.inl (hAll48.2 a haCs)
            · intro hAll
              refine ⟨rfl, fun x hx => ?_⟩
              rcases hAll x (List.Mem.tail _ (List.Mem.tail _ hx)) with h48 | h46
              · exact h48
              · exact absurd h46 (digit_ne_46 x (hDigs x hx))
          · simp [hcond] at h
        · by_cases hb1 : b = 49
          · subst hb1
            by_cases hcond : (cs.length ≤ 3 && cs.all (fun x => x == 48)) = true
            · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
              subst h
              have hpow : (10 ^ cs.length) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
              simp
            · simp [hcond] at h
          · simp [hb0, hb1] at h
      · simp [hc] at h

theorem readQualityValue_rejects_non_digit_non_dot (bs : List UInt8)
    (hbad : ∃ b ∈ bs, isDigit b = false ∧ b ≠ 46) :
    readQualityValue bs = none := by
  rcases hbad with ⟨b, hmem, hnd, hne⟩
  have hnot : isRfcQValue bs = false := by
    cases bs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil =>
        rcases List.mem_singleton.mp hmem with rfl
        have h0 : b ≠ 48 := fun h0 => by subst h0; cases hnd
        have h1 : b ≠ 49 := fun h1 => by subst h1; cases hnd
        simp [isRfcQValue, h0, h1]
      | cons y ys =>
        by_cases hy : y = 46
        · subst hy
          by_cases hx0 : x = 48
          · subst hx0
            simp only [isRfcQValue, Bool.and_eq_false_iff]
            right
            rw [List.all_eq_false]
            rcases List.mem_cons.mp hmem with rfl | hm1
            · cases hnd
            · rcases List.mem_cons.mp hm1 with rfl | hm2
              · exact absurd rfl hne
              · exact ⟨b, hm2, by simp [hnd]⟩
          · by_cases hx1 : x = 49
            · subst hx1
              simp only [isRfcQValue, Bool.and_eq_false_iff]
              right
              rw [List.all_eq_false]
              rcases List.mem_cons.mp hmem with rfl | hm1
              · cases hnd
              · rcases List.mem_cons.mp hm1 with rfl | hm2
                · exact absurd rfl hne
                · have h48 : b ≠ 48 := fun h => by subst h; cases hnd
                  exact ⟨b, hm2, by simp [h48]⟩
            · simp [isRfcQValue, hx0, hx1]
        · simp [isRfcQValue, hy]
  have hs := readQualityValue_sound_complete bs
  rw [hnot] at hs
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hs)

theorem readQualityValue_rejects_long_and_bounded (bs : List UInt8) :
    (bs.length > 5 → readQualityValue bs = none) ∧
    (∀ v, readQualityValue bs = some v → decValLe v { num := 1, fracDigits := 0 } = true ∧ v.fracDigits ≤ 3) := by
  constructor
  · intro hlen
    have hnot : isRfcQValue bs = false := by
      cases bs with
      | nil => rfl
      | cons x xs =>
        cases xs with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.length_cons] at hlen
          by_cases hy : y = 46
          · subst hy
            by_cases hx0 : x = 48
            · subst hx0
              simp only [isRfcQValue, Bool.and_eq_false_iff, decide_eq_false_iff_not]
              left; omega
            · by_cases hx1 : x = 49
              · subst hx1
                simp only [isRfcQValue, Bool.and_eq_false_iff, decide_eq_false_iff_not]
                left; omega
              · simp [isRfcQValue, hx0, hx1]
          · simp [isRfcQValue, hy]
    have hs := readQualityValue_sound_complete bs
    rw [hnot] at hs
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hs)
  · intro v hv
    have hrfc : isRfcQValue bs = true := by
      rw [← readQualityValue_sound_complete bs, hv]; rfl
    have ⟨v', hv', hle⟩ := readQualityValue_rfc_sound bs hrfc
    rw [hv] at hv'
    injection hv' with hEq
    subst hEq
    refine ⟨hle, ?_⟩
    unfold isRfcQValue at hrfc
    cases bs with
    | nil => simp at hrfc
    | cons x xs =>
      cases xs with
      | nil =>
        by_cases hx0 : x = 48
        · subst hx0; simp [readQualityValue] at hv; subst hv; decide
        · by_cases hx1 : x = 49
          · subst hx1; simp [readQualityValue] at hv; subst hv; decide
          · simp [hx0, hx1] at hrfc
      | cons y ys =>
        by_cases hy : y = 46
        · subst hy
          by_cases hx0 : x = 48
          · subst hx0
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hrfc
            simp only [readQualityValue] at hv
            have hcond : (ys.length ≤ 3 && ys.all isDigit) = true := by
              simp [hrfc.1, hrfc.2]
            simp only [hcond, ↓reduceIte, Option.some.injEq] at hv
            subst hv; exact hrfc.1
          · by_cases hx1 : x = 49
            · subst hx1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hrfc
              simp only [readQualityValue] at hv
              have hcond : (ys.length ≤ 3 && ys.all (fun b => b == 48)) = true := by
                simp [hrfc.1, hrfc.2]
              simp only [hcond, ↓reduceIte, Option.some.injEq] at hv
              subst hv; exact hrfc.1
            · simp [hx0, hx1] at hrfc
        · simp [hy] at hrfc

-- ------------------------------------------------------------
-- 6.2 check_if_the_accepted_encoding_wants_the_coding theorems
-- ------------------------------------------------------------

private theorem parseParamQualityGo_eq_findSome (ps : List (List UInt8)) :
    parseParamQualityGo ps = (ps.findSome? extractValidQ).getD { num := 1, fracDigits := 0 } := by
  induction ps with
  | nil => rfl
  | cons p tail ih =>
    simp only [parseParamQualityGo, List.findSome?_cons, extractValidQ]
    cases hsplit : splitFirstByte 61 (trimOws p) with
    | none => simpa using ih
    | some kv =>
      rcases kv with ⟨k, v⟩
      by_cases hq : eqIgnoreCase (trimOws k) [113] = true
      · simp only [hq, ↓reduceIte]
        cases hqv : readQualityValue (trimOws v) with
        | none => simp
        | some qv => simp
      · have hqf : eqIgnoreCase (trimOws k) [113] = false := Bool.eq_false_iff.mpr hq
        simp only [hqf, Bool.false_eq_true, ↓reduceIte]
        simpa using ih

private theorem parseParamQuality_eq_spec (c : List UInt8) :
    parseParamQuality (splitByte 59 c) = specCodingQuality c := by
  unfold parseParamQuality specCodingQuality
  cases h : splitByte 59 c with
  | nil => simp
  | cons p ps =>
    simp [parseParamQualityGo_eq_findSome]

private theorem acceptEncodingStateLoop_eq_spec
    (wanted : List UInt8) (items : List (List UInt8))
    (hasWanted : Bool) (wantedQ : DecVal) (hasWild : Bool) (wildQ : DecVal) :
    acceptEncodingStateLoop wanted items hasWanted wantedQ hasWild wildQ =
      let nonEmpty := (items.map trimOws).filter (fun c => !c.isEmpty)
      let explicit := nonEmpty.filter (fun c => eqIgnoreCase (codingNameOf c) wanted)
      let wildcards := nonEmpty.filter (fun c => codingNameOf c == [42] && !eqIgnoreCase (codingNameOf c) wanted)
      if hasWanted || !explicit.isEmpty then
        decValPos wantedQ || explicit.any (fun c => decValPos (specCodingQuality c))
      else if hasWild || !wildcards.isEmpty then
        decValPos wildQ || wildcards.any (fun c => decValPos (specCodingQuality c))
      else false := by
  induction items generalizing hasWanted wantedQ hasWild wildQ with
  | nil =>
    cases hasWanted <;> cases hasWild <;> simp [acceptEncodingStateLoop]
  | cons coding rest ih =>
    simp only [acceptEncodingStateLoop]
    by_cases hEmpty : (trimOws coding).isEmpty = true
    · simp only [hEmpty, ↓reduceIte]
      rw [ih]
      simp [List.map_cons, hEmpty]
    · have hNE : (trimOws coding).isEmpty = false := Bool.eq_false_iff.mpr hEmpty
      simp only [hNE, Bool.false_eq_true, ↓reduceIte]
      have hQ : parseParamQuality (splitByte 59 (trimOws coding)) = specCodingQuality (trimOws coding) :=
        parseParamQuality_eq_spec (trimOws coding)
      by_cases hw : eqIgnoreCase (trimOws ((splitByte 59 (trimOws coding)).headD [])) wanted = true
      · have hw' : eqIgnoreCase (codingNameOf (trimOws coding)) wanted = true := hw
        simp only [hw, ↓reduceIte]
        rw [ih]
        simp [List.map_cons, hNE, hw', hQ, decValPos_max, Bool.or_assoc, Bool.or_left_comm]
      · have hwf : eqIgnoreCase (trimOws ((splitByte 59 (trimOws coding)).headD [])) wanted = false :=
          Bool.eq_false_iff.mpr hw
        have hwf' : eqIgnoreCase (codingNameOf (trimOws coding)) wanted = false := hwf
        simp only [hwf, Bool.false_eq_true, ↓reduceIte]
        by_cases hwild : (trimOws ((splitByte 59 (trimOws coding)).headD []) == [42]) = true
        · have hwild' : (codingNameOf (trimOws coding) == [42]) = true := hwild
          simp only [hwild, ↓reduceIte]
          rw [ih]
          simp [List.map_cons, hNE, hwf', hwild', hQ, decValPos_max, Bool.or_assoc, Bool.or_left_comm]
        · have hwildf : (trimOws ((splitByte 59 (trimOws coding)).headD []) == [42]) = false :=
            Bool.eq_false_iff.mpr hwild
          have hwildf' : (codingNameOf (trimOws coding) == [42]) = false := hwildf
          simp only [hwildf, Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          simp [List.map_cons, hNE, hwf', hwildf']

theorem checkAcceptedEncodingWantsCoding_eq_spec (hdr wanted : List UInt8) :
    checkAcceptedEncodingWantsCoding hdr wanted = specWantsCoding hdr wanted := by
  unfold checkAcceptedEncodingWantsCoding specWantsCoding nonEmptyCodings
  cases hdr with
  | nil =>
    simp [splitByte, splitByteAux, trimOws]
  | cons b rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [acceptEncodingStateLoop_eq_spec]
    have hzero : decValPos { num := 0, fracDigits := 0 } = false := by decide
    simp only [Bool.false_or, hzero]
    split
    · rfl
    · split
      · rfl
      · rename_i hne
        simp only [Bool.not_eq_true] at hne
        cases hl : List.filter (fun c => codingNameOf c == [42] && !eqIgnoreCase (codingNameOf c) wanted)
          (List.filter (fun c => !c.isEmpty) (List.map trimOws (splitByte 44 (b :: rest)))) with
        | nil => rfl
        | cons _ _ =>
          rw [hl] at hne
          simp at hne

theorem checkAcceptedEncodingWantsCoding_case_insensitive (hdr w1 w2 : List UInt8)
    (heq : eqIgnoreCase w1 w2 = true) :
    checkAcceptedEncodingWantsCoding hdr w1 = checkAcceptedEncodingWantsCoding hdr w2 := by
  rw [checkAcceptedEncodingWantsCoding_eq_spec, checkAcceptedEncodingWantsCoding_eq_spec]
  unfold specWantsCoding
  have hEqPred : ∀ c, eqIgnoreCase (codingNameOf c) w1 = eqIgnoreCase (codingNameOf c) w2 := by
    intro c
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => eqIgnoreCase_trans h heq, fun h => eqIgnoreCase_trans h (eqIgnoreCase_symm heq)⟩
  simp only [hEqPred]

theorem checkAcceptedEncodingWantsCoding_explicit_zero_overrides_wildcard
    (hdr wanted : List UInt8)
    (hPresent : ∃ c ∈ nonEmptyCodings hdr, eqIgnoreCase (codingNameOf c) wanted = true)
    (hAllZero : ∀ c ∈ nonEmptyCodings hdr, eqIgnoreCase (codingNameOf c) wanted = true →
      decValPos (specCodingQuality c) = false) :
    checkAcceptedEncodingWantsCoding hdr wanted = false := by
  rw [checkAcceptedEncodingWantsCoding_eq_spec]
  unfold specWantsCoding
  rcases hPresent with ⟨c0, hc0Mem, hc0Eq⟩
  have hNonEmpty : (!((nonEmptyCodings hdr).filter (fun c => eqIgnoreCase (codingNameOf c) wanted)).isEmpty) = true := by
    cases hf : (nonEmptyCodings hdr).filter (fun c => eqIgnoreCase (codingNameOf c) wanted) with
    | nil =>
      have hmem : c0 ∈ (nonEmptyCodings hdr).filter (fun c => eqIgnoreCase (codingNameOf c) wanted) :=
        List.mem_filter.mpr ⟨hc0Mem, hc0Eq⟩
      rw [hf] at hmem
      simp at hmem
    | cons _ _ => rfl
  rw [Bool.eq_false_iff]
  intro hAny
  simp only [hNonEmpty, ↓reduceIte] at hAny
  rw [List.any_eq_true] at hAny
  rcases hAny with ⟨c, hcMem, hcPos⟩
  rw [List.mem_filter] at hcMem
  have hz := hAllZero c hcMem.1 hcMem.2
  rw [hz] at hcPos
  contradiction

private theorem dropWhile_eq_nil_of_all (p : UInt8 → Bool) (bs : List UInt8)
    (h : ∀ b ∈ bs, p b = true) : bs.dropWhile p = [] := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.dropWhile, h x (List.Mem.head _)]
    exact ih (fun b hb => h b (List.Mem.tail _ hb))

private theorem trimOws_empty_of_all_ows (bs : List UInt8) (h : ∀ b ∈ bs, isOws b = true) :
    trimOws bs = [] := by
  unfold trimOws
  rw [dropWhile_eq_nil_of_all isOws bs h]
  rfl

private theorem splitByteAux_all_mem (sep : UInt8) (acc bs : List UInt8)
    (P : UInt8 → Prop) (hacc : ∀ b ∈ acc, P b) (hbs : ∀ b ∈ bs, P b) :
    ∀ seg ∈ splitByteAux sep acc bs, ∀ b ∈ seg, P b := by
  induction bs generalizing acc with
  | nil =>
    intro seg hseg b hb
    simp [splitByteAux] at hseg
    subst hseg
    exact hacc b (List.mem_reverse.mp hb)
  | cons x xs ih =>
    simp only [splitByteAux]
    by_cases hx : x = sep
    · simp only [beq_iff_eq, hx, ↓reduceIte]
      intro seg hseg
      cases hseg with
      | head =>
        intro b hb
        exact hacc b (List.mem_reverse.mp hb)
      | tail _ hmem =>
        exact ih [] (fun _ h => nomatch h) (fun b hb => hbs b (List.Mem.tail _ hb)) seg hmem
    · simp only [beq_iff_eq, hx, ↓reduceIte]
      exact ih (x :: acc)
        (fun b hb => by cases hb with | head => exact hbs x (List.Mem.head _) | tail _ hm => exact hacc b hm)
        (fun b hb => hbs b (List.Mem.tail _ hb))

theorem checkAcceptedEncodingWantsCoding_only_commas_or_ows_false (hdr wanted : List UInt8)
    (h : ∀ b ∈ hdr, b == 44 ∨ isOws b) :
    checkAcceptedEncodingWantsCoding hdr wanted = false := by
  rw [checkAcceptedEncodingWantsCoding_eq_spec]
  unfold specWantsCoding nonEmptyCodings
  have hseg : ∀ seg ∈ splitByte 44 hdr, ∀ b ∈ seg, isOws b = true := by
    have hsplit := splitByteAux_all_mem 44 [] hdr (fun b => b == 44 ∨ isOws b)
      (fun _ hm => nomatch hm) h
    intro seg hmem b hb
    have hnot44 : b ≠ 44 := by
      clear h
      have : ∀ (acc xs : List UInt8) (s : List UInt8), (∀ y ∈ acc, y ≠ 44) → s ∈ splitByteAux 44 acc xs → 44 ∉ s := by
        intro acc xs s hacc hs
        induction xs generalizing acc with
        | nil =>
          simp [splitByteAux] at hs
          subst hs
          exact fun hm => hacc 44 (List.mem_reverse.mp hm) rfl
        | cons x xs ihxs =>
          simp only [splitByteAux] at hs
          by_cases hx : x = 44
          · simp [hx] at hs
            cases hs with
            | inl hhd =>
              subst hhd
              exact fun hm => hacc 44 (List.mem_reverse.mp hm) rfl
            | inr htl => exact ihxs [] (fun _ h => nomatch h) htl
          · simp [hx] at hs
            exact ihxs (x :: acc) (fun y hy => by cases hy with | head => exact hx | tail _ h => exact hacc y h) hs
      exact fun h44 => this [] hdr seg (fun _ hm => nomatch hm) hmem (h44 ▸ hb)
    cases hsplit seg hmem b hb with
    | inl h44 => exact absurd (beq_iff_eq.mp h44) hnot44
    | inr hows => simpa using hows
  have hnil : ((splitByte 44 hdr).map trimOws).filter (fun c => !c.isEmpty) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨seg, hsegMem, rfl⟩
    rw [trimOws_empty_of_all_ows seg (hseg seg hsegMem)]
    simp
  simp [hnil]

-- ------------------------------------------------------------
-- 6.3 check_if_the_list_carries_the_token theorems
-- ------------------------------------------------------------

private theorem checkListCarriesTokenLoop_eq_any (members : List (List UInt8)) (token : List UInt8) :
    checkListCarriesTokenLoop members token = members.any (fun m => eqIgnoreCase (trimOws m) token) := by
  induction members with
  | nil => rfl
  | cons m rest ih =>
    simp only [checkListCarriesTokenLoop, List.any_cons]
    split <;> simp [*]

theorem checkListCarriesToken_eq_spec (commas token : List UInt8) :
    checkListCarriesToken commas token = specListCarriesToken commas token :=
  checkListCarriesTokenLoop_eq_any (splitByte 44 commas) token

theorem checkListCarriesToken_case_insensitive (commas t1 t2 : List UInt8)
    (heq : eqIgnoreCase t1 t2 = true) :
    checkListCarriesToken commas t1 = checkListCarriesToken commas t2 := by
  rw [checkListCarriesToken_eq_spec, checkListCarriesToken_eq_spec]
  unfold specListCarriesToken
  have hEqPred : ∀ m, eqIgnoreCase (trimOws m) t1 = eqIgnoreCase (trimOws m) t2 := by
    intro m
    rw [Bool.eq_iff_iff]
    exact ⟨fun h => eqIgnoreCase_trans h heq, fun h => eqIgnoreCase_trans h (eqIgnoreCase_symm heq)⟩
  simp only [hEqPred]

theorem checkListCarriesToken_single_token_exact (commas token : List UInt8)
    (hNoComma : 44 ∉ commas) (hNoOws : ∀ b ∈ commas, isOws b = false) :
    checkListCarriesToken commas token = eqIgnoreCase commas token := by
  rw [checkListCarriesToken_eq_spec]
  unfold specListCarriesToken splitByte
  rw [splitByteAux_no_sep 44 [] commas hNoComma]
  simp [trimOws_no_ows commas hNoOws]

theorem checkListCarriesToken_append_sep (a b token : List UInt8) :
    checkListCarriesToken (a ++ 44 :: b) token =
      (checkListCarriesToken a token || checkListCarriesToken b token) := by
  rw [checkListCarriesToken_eq_spec, checkListCarriesToken_eq_spec, checkListCarriesToken_eq_spec]
  unfold specListCarriesToken
  rw [splitByte_append_sep 44 a b, List.any_append]

-- ------------------------------------------------------------
-- 6.4 decide_keep_alive theorems
-- ------------------------------------------------------------

private theorem getHeader_none_of_allConnection_nil (headers : List HeaderPair)
    (h : allConnectionHeaders headers = []) :
    getHeader headers hdrConnection = [] := by
  induction headers with
  | nil => rfl
  | cons p rest ih =>
    simp only [allConnectionHeaders, List.filter_cons] at h
    by_cases hp : eqIgnoreCase p.name hdrConnection = true
    · simp [hp] at h
    · have hpf : eqIgnoreCase p.name hdrConnection = false := Bool.eq_false_iff.mpr hp
      simp only [hpf] at h
      simp only [getHeader, hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih h

private theorem getHeader_eq_singleton_of_allConnection_singleton (headers : List HeaderPair) (v : List UInt8)
    (h : allConnectionHeaders headers = [v]) :
    getHeader headers hdrConnection = v := by
  induction headers with
  | nil => simp [allConnectionHeaders] at h
  | cons p rest ih =>
    simp only [allConnectionHeaders, List.filter_cons] at h
    by_cases hp : eqIgnoreCase p.name hdrConnection = true
    · simp only [hp, ↓reduceIte, List.map_cons, List.cons.injEq] at h
      simp only [getHeader, hp, ↓reduceIte]
      exact h.1
    · have hpf : eqIgnoreCase p.name hdrConnection = false := Bool.eq_false_iff.mpr hp
      simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
      simp only [getHeader, hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih h

theorem decideKeepAlive_satisfies_rfcSpec (ver : HttpVersion) (headers : List HeaderPair) :
    RfcKeepAliveSpec ver headers (decideKeepAlive ver headers) := by
  have hAnyClose :
      ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
        (fun c => checkListCarriesToken c tokClose) = true ↔
      HasConnectionToken headers tokClose := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, htok⟩
      rcases List.mem_map.mp hc with ⟨h, hhf, rfl⟩
      rcases List.mem_filter.mp hhf with ⟨hhm, hhn⟩
      exact ⟨h, hhm, hhn, htok⟩
    · rintro ⟨h, hhm, hhn, htok⟩
      exact ⟨h.value, List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hhm, hhn⟩, rfl⟩, htok⟩
  have hAnyKA :
      ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
        (fun c => checkListCarriesToken c tokKeepAlive) = true ↔
      HasConnectionToken headers tokKeepAlive := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c, hc, htok⟩
      rcases List.mem_map.mp hc with ⟨h, hhf, rfl⟩
      rcases List.mem_filter.mp hhf with ⟨hhm, hhn⟩
      exact ⟨h, hhm, hhn, htok⟩
    · rintro ⟨h, hhm, hhn, htok⟩
      exact ⟨h.value, List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hhm, hhn⟩, rfl⟩, htok⟩
  unfold RfcKeepAliveSpec decideKeepAlive
  change (HasConnectionToken headers tokClose → _) ∧ _
  by_cases hc : HasConnectionToken headers tokClose
  · have hcBool : ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
        (fun c => checkListCarriesToken c tokClose) = true := hAnyClose.mpr hc
    simp only [hcBool, ↓reduceIte]
    exact ⟨fun _ => trivial, fun hnc => absurd hc hnc, fun hnc => absurd hc hnc⟩
  · have hcBool : ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
        (fun c => checkListCarriesToken c tokClose) = false := Bool.eq_false_iff.mpr (mt hAnyClose.mp hc)
    by_cases hk : HasConnectionToken headers tokKeepAlive
    · have hkBool : ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
          (fun c => checkListCarriesToken c tokKeepAlive) = true := hAnyKA.mpr hk
      simp only [hcBool, Bool.false_eq_true, ↓reduceIte, hkBool]
      exact ⟨fun hc' => absurd hc' hc, fun _ _ => trivial, fun _ hnk => absurd hk hnk⟩
    · have hkBool : ((headers.filter (fun h => eqIgnoreCase h.name hdrConnection)).map (fun h => h.value)).any
          (fun c => checkListCarriesToken c tokKeepAlive) = false := Bool.eq_false_iff.mpr (mt hAnyKA.mp hk)
      simp only [hcBool, Bool.false_eq_true, ↓reduceIte, hkBool]
      exact ⟨fun hc' => absurd hc' hc, fun _ hk' => absurd hk' hk, fun _ _ => trivial⟩

theorem decideKeepAlive_iff_rfcSpec (ver : HttpVersion) (headers : List HeaderPair) :
    decideKeepAlive ver headers = true ↔
      (¬ HasConnectionToken headers tokClose ∧
        (HasConnectionToken headers tokKeepAlive ∨ ver = HttpVersion.http11)) := by
  have hspec := decideKeepAlive_satisfies_rfcSpec ver headers
  unfold RfcKeepAliveSpec at hspec
  rcases hspec with ⟨hC, hK, hD⟩
  by_cases hc : HasConnectionToken headers tokClose
  · simp [hc, hC hc]
  · by_cases hk : HasConnectionToken headers tokKeepAlive
    · simp [hc, hk, hK hc hk]
    · simp only [hc, not_false_eq_true, hk, false_or, true_and]
      rw [hD hc hk]
      cases ver <;> simp

theorem decideKeepAlive_no_connection_header (ver : HttpVersion) (headers : List HeaderPair)
    (h : allConnectionHeaders headers = []) :
    decideKeepAlive ver headers = decide (ver == HttpVersion.http11) := by
  unfold decideKeepAlive
  change (if (allConnectionHeaders headers).any (fun c => checkListCarriesToken c tokClose) then false
    else if (allConnectionHeaders headers).any (fun c => checkListCarriesToken c tokKeepAlive) then true
    else ver == HttpVersion.http11) = decide (ver == HttpVersion.http11)
  rw [h]
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte]
  cases ver <;> rfl

theorem decideKeepAlive_close_always_wins (ver : HttpVersion) (headers : List HeaderPair)
    (hClose : ∃ c ∈ allConnectionHeaders headers, checkListCarriesToken c tokClose = true) :
    decideKeepAlive ver headers = false := by
  unfold decideKeepAlive
  have hAny : (allConnectionHeaders headers).any (fun c => checkListCarriesToken c tokClose) = true := by
    rw [List.any_eq_true]
    exact hClose
  change (if (allConnectionHeaders headers).any (fun c => checkListCarriesToken c tokClose) then false
    else if (allConnectionHeaders headers).any (fun c => checkListCarriesToken c tokKeepAlive) then true
    else ver == HttpVersion.http11) = false
  simp [hAny]

theorem decideKeepAlive_close_without_keepalive (ver : HttpVersion) (headers : List HeaderPair)
    (hClose : checkListCarriesToken (getHeader headers hdrConnection) tokClose = true)
    (_hNoKA : checkListCarriesToken (getHeader headers hdrConnection) tokKeepAlive = false) :
    decideKeepAlive ver headers = false := by
  apply decideKeepAlive_close_always_wins
  have hmem : ∀ hs : List HeaderPair,
      checkListCarriesToken (getHeader hs hdrConnection) tokClose = true →
      getHeader hs hdrConnection ∈ allConnectionHeaders hs := by
    intro hs hc
    induction hs with
    | nil =>
      simp only [getHeader] at hc
      have hff : checkListCarriesToken [] tokClose = false := by decide
      rw [hff] at hc
      contradiction
    | cons p rest ih =>
      by_cases hp : eqIgnoreCase p.name hdrConnection = true
      · simp only [getHeader, hp, ↓reduceIte]
        rw [allConnectionHeaders, List.mem_map]
        exact ⟨p, List.mem_filter.mpr ⟨List.mem_cons_self .., hp⟩, rfl⟩
      · have hpf : eqIgnoreCase p.name hdrConnection = false := Bool.eq_false_iff.mpr hp
        simp only [getHeader, hpf, Bool.false_eq_true, ↓reduceIte] at hc ⊢
        rcases List.mem_map.mp (ih hc) with ⟨q, hqf, hqv⟩
        rcases List.mem_filter.mp hqf with ⟨hqm, hqn⟩
        rw [allConnectionHeaders, List.mem_map]
        exact ⟨q, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hqm, hqn⟩, hqv⟩
  exact ⟨getHeader headers hdrConnection, hmem headers hClose, hClose⟩

theorem decideKeepAlive_dual_token_closes :
    let hs := [{ name := hdrConnection, value := tokClose ++ [44, 32] ++ tokKeepAlive }]
    decideKeepAlive HttpVersion.http11 hs = false ∧ RfcKeepAliveSpec HttpVersion.http11 hs false := by
  refine ⟨by decide, ?_⟩
  exact decideKeepAlive_satisfies_rfcSpec HttpVersion.http11 _

theorem decideKeepAlive_duplicate_header_closes :
    let hs := [{ name := hdrConnection, value := tokKeepAlive }, { name := hdrConnection, value := tokClose }]
    decideKeepAlive HttpVersion.http11 hs = false ∧ RfcKeepAliveSpec HttpVersion.http11 hs false := by
  refine ⟨by decide, ?_⟩
  exact decideKeepAlive_satisfies_rfcSpec HttpVersion.http11 _

-- ------------------------------------------------------------
-- 6.5 decode_the_form_text_span theorems
-- ------------------------------------------------------------

private theorem urlDecodeQueryAux_length_le (span out : List UInt8)
    (h : urlDecodeQueryAux span = some out) : out.length ≤ span.length := by
  match span with
  | [] =>
    simp [urlDecodeQueryAux] at h
    subst h
    simp
  | 37 :: h1 :: h2 :: rest =>
    simp only [urlDecodeQueryAux] at h
    split at h
    · split at h
      · rename_i tail htail
        injection h with hEq
        subst hEq
        have ih := urlDecodeQueryAux_length_le rest tail htail
        simp
        omega
      · contradiction
    · contradiction
  | 37 :: [] =>
    simp [urlDecodeQueryAux] at h
  | 37 :: [h1] =>
    simp [urlDecodeQueryAux] at h
  | 43 :: rest =>
    simp only [urlDecodeQueryAux] at h
    split at h
    · rename_i tail htail
      injection h with hEq
      subst hEq
      have ih := urlDecodeQueryAux_length_le rest tail htail
      simp
      omega
    · contradiction
  | b :: rest =>
    by_cases hb37 : b = 37
    · subst hb37
      cases rest with
      | nil => simp [urlDecodeQueryAux] at h
      | cons x xs =>
        cases xs with
        | nil => simp [urlDecodeQueryAux] at h
        | cons y ys =>
          simp only [urlDecodeQueryAux] at h
          split at h
          · split at h
            · rename_i tail htail
              injection h with hEq
              subst hEq
              have ih := urlDecodeQueryAux_length_le ys tail htail
              simp
              omega
            · contradiction
          · contradiction
    · by_cases hb43 : b = 43
      · subst hb43
        simp only [urlDecodeQueryAux] at h
        split at h
        · rename_i tail htail
          injection h with hEq
          subst hEq
          have ih := urlDecodeQueryAux_length_le rest tail htail
          simp
          omega
        · contradiction
      · have hcall : urlDecodeQueryAux (b :: rest) =
            match urlDecodeQueryAux rest with
            | some tail => some (b :: tail)
            | none => none := by
          cases rest with
          | nil => simp [urlDecodeQueryAux]
          | cons c cs =>
            cases cs with
            | nil => simp [urlDecodeQueryAux]
            | cons d ds => simp [urlDecodeQueryAux, hb37]
        rw [hcall] at h
        split at h
        · rename_i tail htail
          injection h with hEq
          subst hEq
          have ih := urlDecodeQueryAux_length_le rest tail htail
          simp
          omega
        · contradiction
termination_by span.length

theorem decodeFormTextSpan_length_le (span : List UInt8) :
    (decodeFormTextSpan span).length ≤ span.length := by
  unfold decodeFormTextSpan
  split
  · simp
  · cases h : urlDecodeQueryAux span with
    | none => simp
    | some out =>
      simp only [Option.getD_some]
      exact urlDecodeQueryAux_length_le span out h

private theorem urlDecodeQueryAux_plain (span : List UInt8)
    (h37 : 37 ∉ span) (h43 : 43 ∉ span) :
    urlDecodeQueryAux span = some span := by
  induction span with
  | nil => rfl
  | cons b rest ih =>
    have hb37 : b ≠ 37 := fun h => h37 (h ▸ List.Mem.head _)
    have hb43 : b ≠ 43 := fun h => h43 (h ▸ List.Mem.head _)
    have hr37 : 37 ∉ rest := fun h => h37 (List.Mem.tail _ h)
    have hr43 : 43 ∉ rest := fun h => h43 (List.Mem.tail _ h)
    have ih' := ih hr37 hr43
    have hstep : urlDecodeQueryAux (b :: rest) =
        match urlDecodeQueryAux rest with
        | some tail => some (b :: tail)
        | none => none := by
      cases rest with
      | nil => simp [urlDecodeQueryAux]
      | cons c cs =>
        cases cs with
        | nil => simp [urlDecodeQueryAux]
        | cons d ds => simp [urlDecodeQueryAux, hb37]
    rw [hstep, ih']

theorem decodeFormTextSpan_plain_identity (span : List UInt8)
    (h37 : 37 ∉ span) (h43 : 43 ∉ span) :
    decodeFormTextSpan span = span := by
  unfold decodeFormTextSpan
  split
  · rename_i he
    exact (List.isEmpty_iff.mp he).symm
  · rw [urlDecodeQueryAux_plain span h37 h43]
    rfl

theorem decodeFormTextSpan_single_pass_not_double :
    decodeFormTextSpan [37, 50, 53, 52, 49] = [37, 52, 49] := by
  decide

private theorem hexUpper_roundtrip (b : UInt8) :
    isXDigit (hexUpperDigit (b >>> 4)) = true ∧
    isXDigit (hexUpperDigit (b &&& 0x0f)) = true ∧
    ((fromHex (hexUpperDigit (b >>> 4)) <<< 4) ||| fromHex (hexUpperDigit (b &&& 0x0f))) = b := by
  have h16 : ∀ (x : UInt8), x < 16 →
      isXDigit (hexUpperDigit x) = true ∧ fromHex (hexUpperDigit x) = x := by
    intro x hx
    revert x hx
    decide
  have hhi : b >>> 4 < 16 := by
    revert b
    decide
  have hlo : b &&& 0x0f < 16 := by
    revert b
    decide
  have ⟨hxhi, hfhi⟩ := h16 (b >>> 4) hhi
  have ⟨hxlo, hflo⟩ := h16 (b &&& 0x0f) hlo
  refine ⟨hxhi, hxlo, ?_⟩
  rw [hfhi, hflo]
  revert b
  decide

private theorem urlDecodeQueryAux_formEncode (bs : List UInt8) :
    urlDecodeQueryAux (formEncodeQuery bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [formEncodeQuery]
    by_cases hb32 : b = 32
    · subst hb32
      have hb32b : ((32 : UInt8) == 32) = true := rfl
      simp only [hb32b, ↓reduceIte, urlDecodeQueryAux]
      rw [ih]
    · have hb32b : (b == 32) = false := beq_false_of_ne hb32
      simp only [hb32b, Bool.false_eq_true, ↓reduceIte]
      by_cases hunr : isUnreservedFormByte b = true
      · simp only [hunr, ↓reduceIte]
        have hb37 : b ≠ 37 := by
          intro h; subst h; simp [isUnreservedFormByte] at hunr
        have hb43 : b ≠ 43 := by
          intro h; subst h; simp [isUnreservedFormByte] at hunr
        have hstep : urlDecodeQueryAux (b :: formEncodeQuery rest) =
            match urlDecodeQueryAux (formEncodeQuery rest) with
            | some tail => some (b :: tail)
            | none => none := by
          cases formEncodeQuery rest with
          | nil => simp [urlDecodeQueryAux]
          | cons c cs =>
            cases cs with
            | nil => simp [urlDecodeQueryAux]
            | cons d ds => simp [urlDecodeQueryAux, hb37]
        rw [hstep, ih]
      · have hunrf : isUnreservedFormByte b = false := Bool.eq_false_iff.mpr hunr
        simp only [hunrf, Bool.false_eq_true, ↓reduceIte]
        have ⟨hxhi, hxlo, hrec⟩ := hexUpper_roundtrip b
        simp only [urlDecodeQueryAux, hxhi, hxlo, Bool.and_self, ↓reduceIte]
        rw [ih, hrec]

theorem decodeFormTextSpan_roundtrip_formEncode (bs : List UInt8) :
    decodeFormTextSpan (formEncodeQuery bs) = bs := by
  cases bs with
  | nil => rfl
  | cons x xs =>
    unfold decodeFormTextSpan
    have hne : (formEncodeQuery (x :: xs)).isEmpty = false := by
      simp only [formEncodeQuery]
      split
      · rfl
      · split <;> rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, urlDecodeQueryAux_formEncode]
    rfl

private theorem urlDecodeQueryAux_trailing_percent (pfx : List UInt8) :
    urlDecodeQueryAux (pfx ++ [37]) = none := by
  match pfx with
  | [] => simp [urlDecodeQueryAux]
  | [a] =>
    by_cases ha37 : a = 37
    · subst ha37; simp [urlDecodeQueryAux]
    · by_cases ha43 : a = 43
      · subst ha43; simp [urlDecodeQueryAux]
      · simp [urlDecodeQueryAux]
  | 37 :: h1 :: h2 :: rest =>
    simp only [List.cons_append, urlDecodeQueryAux]
    split
    · rw [urlDecodeQueryAux_trailing_percent rest]
    · rfl
  | b :: c :: rest =>
    by_cases hb37 : b = 37
    · subst hb37
      have hcnot : isXDigit 37 = false := by decide
      cases rest with
      | nil => simp [urlDecodeQueryAux, hcnot]
      | cons d ds =>
        simp only [List.cons_append, urlDecodeQueryAux]
        split
        · rw [urlDecodeQueryAux_trailing_percent ds]
        · rfl
    · by_cases hb43 : b = 43
      · subst hb43
        simp only [List.cons_append, urlDecodeQueryAux]
        have ih := urlDecodeQueryAux_trailing_percent (c :: rest)
        simp only [List.cons_append] at ih
        simp [ih]
      · have hstep : urlDecodeQueryAux (b :: (c :: (rest ++ [37]))) =
            match urlDecodeQueryAux (c :: (rest ++ [37])) with
            | some tail => some (b :: tail)
            | none => none := by
          cases rest with
          | nil => simp [urlDecodeQueryAux, hb37]
          | cons d ds => simp [urlDecodeQueryAux, hb37]
        simp only [List.cons_append]
        rw [hstep]
        have ih := urlDecodeQueryAux_trailing_percent (c :: rest)
        simp only [List.cons_append] at ih
        rw [ih]
termination_by pfx.length

theorem decodeFormTextSpan_invalid_pct_collapses (pfx : List UInt8) :
    decodeFormTextSpan (pfx ++ [37]) = [] := by
  unfold decodeFormTextSpan
  have hne : (pfx ++ [37]).isEmpty = false := by
    cases pfx <;> simp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [urlDecodeQueryAux_trailing_percent pfx]
  rfl

-- ------------------------------------------------------------
-- 6.6 get_the_query_value theorems
-- ------------------------------------------------------------

private theorem lookupFirst_eq_find (pairs : List QueryPair) (name : List UInt8) :
    lookupFirstQueryPair pairs name = (pairs.find? (fun p => p.name == name)).map (fun p => p.value) := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    simp only [lookupFirstQueryPair, List.find?]
    by_cases h : p.name == name
    · simp [h]
    · simp [h, ih]

theorem getQueryValue_eq_spec (reqQuery : Option (List UInt8)) (name : List UInt8) :
    getQueryValue reqQuery name = specQueryValue reqQuery name := by
  unfold getQueryValue specQueryValue decodeQueryPairs
  cases reqQuery with
  | none => rfl
  | some raw =>
    cases raw with
    | nil => rfl
    | cons b rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact lookupFirst_eq_find _ name

theorem getQueryValue_null_or_empty_none (name : List UInt8) :
    getQueryValue none name = none ∧ getQueryValue (some []) name = none := by
  constructor <;> rfl

private theorem tokenizeAllSkipLastAux_length_sum (sep : UInt8) (acc bs : List UInt8) :
    ((tokenizeAllSkipLastAux sep acc bs).map List.length).sum ≤ acc.length + bs.length := by
  match bs with
  | [] =>
    simp [tokenizeAllSkipLastAux]
  | [b] =>
    simp only [tokenizeAllSkipLastAux]
    split <;> simp <;> omega
  | b :: c :: rest =>
    simp only [tokenizeAllSkipLastAux]
    split
    · have ih := tokenizeAllSkipLastAux_length_sum sep [] (c :: rest)
      simp at ih ⊢
      omega
    · have ih := tokenizeAllSkipLastAux_length_sum sep (b :: acc) (c :: rest)
      simp at ih ⊢
      omega
termination_by bs.length

private theorem splitFirstByteAux_snd_length (sep : UInt8) (acc bs a b : List UInt8)
    (h : splitFirstByteAux sep acc bs = some (a, b)) :
    b.length ≤ bs.length := by
  induction bs generalizing acc with
  | nil => simp [splitFirstByteAux] at h
  | cons x xs ih =>
    simp only [splitFirstByteAux] at h
    split at h
    · injection h with hEq
      have hb : b = xs := (Prod.ext_iff.mp hEq).2.symm
      subst hb
      simp
    · have := ih (x :: acc) h
      simp
      omega

private theorem parseQueryPair_val_length_le (rawPair : List UInt8) :
    (parseQueryPair rawPair).value.length ≤ rawPair.length := by
  unfold parseQueryPair splitFirstByte
  cases h : splitFirstByteAux 61 [] rawPair with
  | none => simp
  | some nv =>
    rcases nv with ⟨rawN, rawV⟩
    have hdec := decodeFormTextSpan_length_le rawV
    have hsplit := splitFirstByteAux_snd_length 61 [] rawPair rawN rawV h
    simp only
    omega

private theorem mem_sum_le_of_map {α : Type} (f : α → Nat) (xs : List α) (x : α) (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases hx with
    | head => simp
    | tail _ hm =>
      have := ih hm
      simp
      omega

theorem getQueryValue_length_bound (raw name val : List UInt8)
    (h : getQueryValue (some raw) name = some val) :
    val.length ≤ raw.length := by
  rw [getQueryValue_eq_spec] at h
  unfold specQueryValue at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨pair, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  rw [List.mem_map] at hmem
  rcases hmem with ⟨rawPair, hrawMem, rfl⟩
  have hv := parseQueryPair_val_length_le rawPair
  cases raw with
  | nil => simp [tokenizeAllSkipLast] at hrawMem
  | cons x xs =>
    have hsum := tokenizeAllSkipLastAux_length_sum 38 [] (x :: xs)
    have hle : rawPair.length ≤ ((tokenizeAllSkipLastAux 38 [] (x :: xs)).map List.length).sum := by
      apply mem_sum_le_of_map List.length _ rawPair
      simpa [tokenizeAllSkipLast] using hrawMem
    simp only [List.length_nil, Nat.zero_add] at hsum
    omega

private theorem tokenizeAllSkipLastAux_append_sep (sep : UInt8) (acc raw : List UInt8)
    (hne : raw ≠ []) (hlast : raw.getLast? ≠ some sep) :
    tokenizeAllSkipLastAux sep acc (raw ++ [sep]) = tokenizeAllSkipLastAux sep acc raw := by
  match raw with
  | [] => contradiction
  | [x] =>
    have hx : x ≠ sep := by
      intro hEq; subst hEq; simp at hlast
    simp [tokenizeAllSkipLastAux, hx]
  | x :: y :: rest =>
    have hne' : y :: rest ≠ [] := by simp
    have hlast' : (y :: rest).getLast? ≠ some sep := by
      simpa [List.getLast?] using hlast
    simp only [List.cons_append, tokenizeAllSkipLastAux]
    split
    · have ih := tokenizeAllSkipLastAux_append_sep sep [] (y :: rest) hne' hlast'
      simpa [List.cons_append] using ih
    · have ih := tokenizeAllSkipLastAux_append_sep sep (x :: acc) (y :: rest) hne' hlast'
      simpa [List.cons_append] using ih

theorem getQueryValue_trailing_amp_idempotent (raw name : List UInt8)
    (hne : raw ≠ []) (hlast : raw.getLast? ≠ some 38) :
    getQueryValue (some (raw ++ [38])) name = getQueryValue (some raw) name := by
  rw [getQueryValue_eq_spec, getQueryValue_eq_spec]
  unfold specQueryValue tokenizeAllSkipLast
  cases raw with
  | nil => contradiction
  | cons b rest =>
    have h := tokenizeAllSkipLastAux_append_sep 38 [] (b :: rest) hne hlast
    simp only [List.cons_append] at h ⊢
    rw [h]

private theorem tokenizeAllSkipLastAux_head_sep (sep : UInt8) (acc a b : List UInt8)
    (hNoSep : sep ∉ a) :
    ∃ tail, tokenizeAllSkipLastAux sep acc (a ++ sep :: b) = (acc.reverse ++ a) :: tail := by
  induction a generalizing acc with
  | nil =>
    cases b with
    | nil => exact ⟨[], by simp [tokenizeAllSkipLastAux]⟩
    | cons y ys => exact ⟨tokenizeAllSkipLastAux sep [] (y :: ys), by simp [tokenizeAllSkipLastAux]⟩
  | cons x xs ih =>
    have hx : x ≠ sep := fun hEq => hNoSep (hEq ▸ List.Mem.head _)
    have hrest : sep ∉ xs := fun hm => hNoSep (List.Mem.tail _ hm)
    cases xs with
    | nil =>
      cases b with
      | nil =>
        exact ⟨[], by simp [tokenizeAllSkipLastAux, hx, List.reverse_cons]⟩
      | cons y ys =>
        have ⟨t, ht⟩ := ih (x :: acc) hrest
        exact ⟨t, by simpa [tokenizeAllSkipLastAux, hx, List.reverse_cons] using ht⟩
    | cons z zs =>
      have ⟨t, ht⟩ := ih (x :: acc) hrest
      exact ⟨t, by simpa [tokenizeAllSkipLastAux, hx, List.reverse_cons] using ht⟩

private theorem splitFirstByteAux_sep (sep : UInt8) (acc a b : List UInt8) (hNoSep : sep ∉ a) :
    splitFirstByteAux sep acc (a ++ sep :: b) = some (acc.reverse ++ a, b) := by
  induction a generalizing acc with
  | nil => simp [splitFirstByteAux]
  | cons x xs ih =>
    have hx : x ≠ sep := fun hEq => hNoSep (hEq ▸ List.Mem.head _)
    have hrest : sep ∉ xs := fun hm => hNoSep (List.Mem.tail _ hm)
    simp only [List.cons_append, splitFirstByteAux, beq_iff_eq, hx, ↓reduceIte]
    rw [ih (x :: acc) hrest]
    simp [List.reverse_cons]

theorem getQueryValue_first_match_wins (k1 v1 rest name : List UInt8)
    (hkAmp : 38 ∉ k1) (hvAmp : 38 ∉ v1) (hkEq : 61 ∉ k1)
    (hName : decodeFormTextSpan k1 = name) :
    getQueryValue (some (k1 ++ 61 :: v1 ++ 38 :: rest)) name = some (decodeFormTextSpan v1) := by
  have hPairNoAmp : 38 ∉ k1 ++ 61 :: v1 := by
    intro hm
    rcases List.mem_append.mp hm with hk | hv
    · exact hkAmp hk
    · cases hv with
      | tail _ hvm => exact hvAmp hvm
  have hNonEmpty : k1 ++ 61 :: v1 ++ 38 :: rest ≠ [] := by
    cases k1 <;> simp
  have ⟨tail, htok⟩ := tokenizeAllSkipLastAux_head_sep 38 [] (k1 ++ 61 :: v1) rest hPairNoAmp
  have hassoc : k1 ++ 61 :: v1 ++ 38 :: rest = (k1 ++ 61 :: v1) ++ 38 :: rest := by simp
  unfold getQueryValue decodeQueryPairs
  cases hraw : k1 ++ 61 :: v1 ++ 38 :: rest with
  | nil => exact absurd hraw hNonEmpty
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, tokenizeAllSkipLast]
    rw [← hraw, hassoc, htok]
    simp only [List.map_cons, lookupFirstQueryPair, List.reverse_nil, List.nil_append]
    have hparse : parseQueryPair (k1 ++ 61 :: v1) =
        { name := decodeFormTextSpan k1, value := decodeFormTextSpan v1 } := by
      unfold parseQueryPair splitFirstByte
      rw [splitFirstByteAux_sep 61 [] k1 v1 hkEq]
      rfl
    rw [hparse]
    simp [hName]

-- ------------------------------------------------------------
-- 6.7 keep_the_result_limit_within_range theorems
-- ------------------------------------------------------------

theorem keepLimitWithinRange_eq_spec (req : Option Int) (defLim maxLim : Int) :
    keepLimitWithinRange req defLim maxLim = specClampedLimit req defLim maxLim := by
  unfold keepLimitWithinRange specClampedLimit
  cases req <;> simp [Int.max_def, Int.min_def] <;> split <;> omega

theorem keepLimitWithinRange_bounds (req : Option Int) (defLim maxLim : Int) :
    1 ≤ keepLimitWithinRange req defLim maxLim ∧
    keepLimitWithinRange req defLim maxLim ≤ max maxLim 1 := by
  unfold keepLimitWithinRange
  simp only [Int.max_def, Int.min_def]
  split <;> split <;> split <;> omega

theorem keepLimitWithinRange_no_overflow (req : Option Int) (defLim maxLim : Int)
    (_hDef : isInt64 defLim) (hMax : isInt64 maxLim)
    (_hReq : ∀ r, req = some r → isInt64 r) :
    isInt64 (keepLimitWithinRange req defLim maxLim) := by
  have ⟨hLo, hHi⟩ := keepLimitWithinRange_bounds req defLim maxLim
  unfold isInt64 int64Min int64Max at *
  simp only [Int.max_def] at hHi
  split at hHi <;> omega

theorem keepLimitWithinRange_idempotent (req : Option Int) (defLim maxLim : Int) :
    keepLimitWithinRange (some (keepLimitWithinRange req defLim maxLim)) defLim maxLim =
      keepLimitWithinRange req defLim maxLim := by
  unfold keepLimitWithinRange
  simp only [Option.getD_some, Int.max_def, Int.min_def]
  repeat' split
  all_goals omega

theorem keepLimitWithinRange_monotone (r1 r2 defLim maxLim : Int) (h : r1 ≤ r2) :
    keepLimitWithinRange (some r1) defLim maxLim ≤ keepLimitWithinRange (some r2) defLim maxLim := by
  unfold keepLimitWithinRange
  simp only [Option.getD_some, Int.max_def, Int.min_def]
  repeat' split
  all_goals omega

-- ------------------------------------------------------------
-- 6.8 check_if_there_are_more_results theorems
-- ------------------------------------------------------------

theorem checkMoreResults_paginated_slice_correct (req : Option Int) (defLim maxLim totalCount : Int) :
    let limit := keepLimitWithinRange req defLim maxLim
    let fetched := min totalCount (limit + 1)
    checkMoreResults fetched limit = true ↔ totalCount > limit := by
  simp only [checkMoreResults, decide_eq_true_eq, Int.min_def]
  split <;> omega

theorem checkMoreResults_clamped_safe (req : Option Int) (defLim maxLim fetched : Int)
    (hFetched : fetched ≤ 1) :
    checkMoreResults fetched (keepLimitWithinRange req defLim maxLim) = false := by
  have hBound := (keepLimitWithinRange_bounds req defLim maxLim).1
  unfold checkMoreResults
  simp
  omega

theorem checkMoreResults_monotone (f1 f2 l1 l2 : Int) :
    (f1 ≤ f2 → checkMoreResults f1 l1 = true → checkMoreResults f2 l1 = true) ∧
    (l1 ≤ l2 → checkMoreResults f1 l2 = true → checkMoreResults f1 l1 = true) := by
  simp only [checkMoreResults, decide_eq_true_eq]
  constructor <;> intro hle hgt <;> omega

theorem checkMoreResults_exact_boundary (limit : Int) :
    checkMoreResults limit limit = false ∧ checkMoreResults (limit + 1) limit = true := by
  simp only [checkMoreResults, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

-- ============================================================
-- 7. Conformance Test Vectors (curated + bounded exhaustive)
-- ============================================================

-- 7.1 Quality Value Vectors
def curatedQualityStrings : List String :=
  [ "", ".", "..", "...", "0", "1", "0.0", "1.0", "1.000", "0.5", "0.123",
    "0.001", "0.999", "1.00", "0.", ".5", "1.", "2", "1.5", "0.1234", "-0.5", "+0.5",
    " 0.5", "0.5 ", "0.5.1", "0x1", "NaN", "inf", "0e1", "a", "00.00",
    "1" ++ String.ofList (List.replicate 538 '0'),
    "0." ++ String.ofList (List.replicate 325 '0') ++ "1" ]

def qualityAlphabet : List UInt8 := [48, 53, 46, 45, 32] -- '0', '5', '.', '-', ' '

def allLenUpTo3 (alpha : List UInt8) : List (List UInt8) :=
  let len1 := alpha.map (fun a => [a])
  let len2 := alpha.flatMap (fun a => alpha.map (fun b => [a, b]))
  let len3 := alpha.flatMap (fun a => alpha.flatMap (fun b => alpha.map (fun c => [a, b, c])))
  len1 ++ len2 ++ len3

def qualityVectors : List (List UInt8) :=
  curatedQualityStrings.map Emit.bytesOf ++ allLenUpTo3 qualityAlphabet

-- 7.2 Accept-Encoding Vectors
def curatedAcceptEncodingVectors : List (List UInt8 × List UInt8) :=
  [ ("", "br"), ("br", "br"), ("BR", "br"), ("Br", "BR"), ("gzip", "br"),
    ("*", "br"), ("*;q=0", "br"), ("*;q=0.0", "br"), ("*;q=0.5", "br"),
    ("br;q=0", "br"), ("br;q=0, *;q=1", "br"), ("*;q=1, br;q=0", "br"),
    ("br;q=0, br;q=0.5", "br"), ("br;q=0.5, br;q=0", "br"),
    ("gzip, br", "br"), ("gzip, deflate, br;q=0.8", "br"),
    ("br;level=1;q=0.5", "br"), ("br;level=1;q=0", "br"),
    ("br;q=invalid", "br"), ("br;q=invalid;q=0", "br"),
    ("br;q=1.5", "br"), ("br;q=.5", "br"), ("br;q=0.", "br"),
    ("br;q=0." ++ String.ofList (List.replicate 325 '0') ++ "1", "br"),
    ("br;q=1" ++ String.ofList (List.replicate 538 '0'), "br"),
    ("br;q=invalid;q=1", "br"),
    ("\t br \t ; \t q \t = \t 0.5 \t", "br"), (", , , br , , ", "br"),
    (";q=1", "br"), ("*;q=0, gzip;q=1", "br"), ("*;q=0, gzip;q=1", "gzip"),
    ("br;Q=0", "br"), ("br;q=", "br"), ("br;q=.", "br"),
    ("br;q=0.000", "br"), ("br;q=0.001", "br"),
    ("*", "*"), ("*;q=0", "*"), (";q=1", ""), ("identity, *;q=0", "br"),
    ("br;foo=bar", "br"), ("  \t , \t ", "br") ].map
      (fun (a, w) => (Emit.bytesOf a, Emit.bytesOf w))

def aeTokens : List String :=
  [ "br", "br;q=0", "br;q=0.5", "gzip", "*", "*;q=0", "*;q=0.5", " " ]

def exhaustiveAcceptEncodingVectors : List (List UInt8 × List UInt8) :=
  let singletons := aeTokens
  let pairs := aeTokens.flatMap (fun a => aeTokens.map (fun b => a ++ "," ++ b))
  let headers := singletons ++ pairs
  ["br", "gzip"].flatMap (fun w => headers.map (fun h => (Emit.bytesOf h, Emit.bytesOf w)))

def acceptEncodingVectors : List (List UInt8 × List UInt8) :=
  curatedAcceptEncodingVectors ++ exhaustiveAcceptEncodingVectors

-- 7.3 Token List Vectors
def curatedTokenListVectors : List (List UInt8 × List UInt8) :=
  [ ("", "close"), ("", ""), (" ", ""), (",", ""), ("close", "close"),
    ("CLOSE", "close"), (" \t ClOsE \t ", "close"),
    ("keep-alive, close", "close"), ("close-enough", "close"),
    ("x-close, close-y", "close"), ("a,,b", ""), ("a,b,", ""),
    (",close,", "close"), ("keep-alive, TE, close", "te"),
    ("Keep-Alive", "keep-alive"), ("close\n", "close") ].map
      (fun (c, t) => (Emit.bytesOf c, Emit.bytesOf t))

def listMembersAlpha : List String := [ "close", "keep-alive", "cl", " ", "" ]

def exhaustiveTokenListVectors : List (List UInt8 × List UInt8) :=
  let lists :=
    listMembersAlpha ++
    listMembersAlpha.flatMap (fun a => listMembersAlpha.map (fun b => a ++ "," ++ b))
  ["close", "keep-alive", ""].flatMap (fun tok =>
    lists.map (fun l => (Emit.bytesOf l, Emit.bytesOf tok)))

def tokenListVectors : List (List UInt8 × List UInt8) :=
  curatedTokenListVectors ++ exhaustiveTokenListVectors

-- 7.4 Keep-Alive Vectors
def connValues : List String :=
  [ "close", "CLOSE", "keep-alive", "Keep-Alive", "upgrade",
    "close, keep-alive", "keep-alive, close", " \t close \t ", "x-close", "" ]

def keepAliveVectors : List (HttpVersion × List HeaderPair) :=
  let versions := [HttpVersion.http10, HttpVersion.http11]
  let noConn := versions.flatMap (fun v =>
    [ (v, []),
      (v, [{ name := Emit.bytesOf "Host", value := Emit.bytesOf "a" }]) ])
  let singleConn := versions.flatMap (fun v =>
    connValues.map (fun cv =>
      (v, [{ name := Emit.bytesOf "Connection", value := Emit.bytesOf cv }])))
  let mixedCaseConn := versions.flatMap (fun v =>
    [ (v, [{ name := Emit.bytesOf "Host", value := Emit.bytesOf "x" },
           { name := Emit.bytesOf "CoNnEcTiOn", value := Emit.bytesOf "close" }]),
      (v, [{ name := Emit.bytesOf "CoNnEcTiOn", value := Emit.bytesOf "keep-alive" }]),
      (v, [{ name := Emit.bytesOf "Connection", value := Emit.bytesOf "keep-alive" },
           { name := Emit.bytesOf "Connection", value := Emit.bytesOf "close" }]),
      (v, [{ name := Emit.bytesOf "Connection", value := Emit.bytesOf "close" },
           { name := Emit.bytesOf "Connection", value := Emit.bytesOf "keep-alive" }]),
      (v, [{ name := Emit.bytesOf "Host", value := Emit.bytesOf "example.com" },
           { name := Emit.bytesOf "User-Agent", value := Emit.bytesOf "test" },
           { name := Emit.bytesOf "Connection", value := Emit.bytesOf "keep-alive" },
           { name := Emit.bytesOf "Connection", value := Emit.bytesOf "close" }]),
      (v, [{ name := Emit.bytesOf "Host", value := Emit.bytesOf "example.com" },
           { name := Emit.bytesOf "Connection", value := Emit.bytesOf "keep-alive" },
           { name := Emit.bytesOf "Accept", value := Emit.bytesOf "*/*" }]) ])
  noConn ++ singleConn ++ mixedCaseConn

-- 7.5 Form Decode Vectors
def curatedFormDecodeStrings : List String :=
  [ "", "abc", "a+b", "1+2", "+++", "%20", "%2520", "%2b", "%2B", "%25", "%2541", "%00",
    "a%00b", "%ff", "%FF", "%", "%2", "%2G", "%G2", "%%41", "%2%", "abc%2",
    "%20+a%2f%3A", "hello%20world%21", "%7e-_.~" ]

def formAlpha2 : List UInt8 := [97, 43, 37, 52, 49, 71] -- 'a', '+', '%', '4', '1', 'G'
def hexProbeBytes : List UInt8 := [48, 50, 52, 97, 70, 71, 37, 43] -- '0', '2', '4', 'a', 'F', 'G', '%', '+'

def formDecodeVectors : List (List UInt8) :=
  let len1 := formAlpha2.map (fun a => [a])
  let len2 := formAlpha2.flatMap (fun a => formAlpha2.map (fun b => [a, b]))
  let pct3 := hexProbeBytes.flatMap (fun h1 => hexProbeBytes.map (fun h2 => [37, h1, h2]))
  curatedFormDecodeStrings.map Emit.bytesOf ++ len1 ++ len2 ++ pct3

-- 7.6 Query Value Vectors
def curatedQueryValueVectors : List (Option (List UInt8) × List UInt8) :=
  [ (none, Emit.bytesOf "a"),
    (none, Emit.bytesOf ""),
    (some (Emit.bytesOf ""), Emit.bytesOf "a"),
    (some (Emit.bytesOf "a=1=2"), Emit.bytesOf "a"),
    (some (Emit.bytesOf "k+1=v+1"), Emit.bytesOf "k 1"),
    (some (Emit.bytesOf "%6b=v%201"), Emit.bytesOf "k"),
    (some (Emit.bytesOf "bad%ZZ=1"), Emit.bytesOf ""),
    (some (Emit.bytesOf "bad%ZZ=1"), Emit.bytesOf "bad%ZZ"),
    (some (Emit.bytesOf "k=bad%ZZ"), Emit.bytesOf "k"),
    (some (Emit.bytesOf "a=1&b=2&c=3"), Emit.bytesOf "A"),
    (some (Emit.bytesOf "a=1&b=2&c=3"), Emit.bytesOf "c"),
    (some (Emit.bytesOf "a=1&b=2&c=3"), Emit.bytesOf "d"),
    (some (Emit.bytesOf "k=%2520&n=1+2"), Emit.bytesOf "k"),
    (some (Emit.bytesOf "k=%2520&n=1+2"), Emit.bytesOf "n"),
    (some (Emit.bytesOf "a=%00b"), Emit.bytesOf "a"),
    (some (Emit.bytesOf "="), Emit.bytesOf ""),
    (some (Emit.bytesOf "=val"), Emit.bytesOf ""),
    (some (Emit.bytesOf "&&"), Emit.bytesOf "") ]

def queryGridStrings : List String :=
  [ "", "a=1", "a=1&b=2", "a=1&a=2", "a&b=", "a=1&", "&a=1", "%61=x+y", "bad%2=1" ]

def queryGridNames : List String := [ "a", "b", "c", "" ]

def queryValueVectors : List (Option (List UInt8) × List UInt8) :=
  curatedQueryValueVectors ++
  queryGridStrings.flatMap (fun q =>
    queryGridNames.map (fun n => (some (Emit.bytesOf q), Emit.bytesOf n)))

-- 7.7 Pagination Limit Vectors
def pagReqVals : List (Option Int) :=
  [ none, some int64Min, some (-1), some 0, some 1, some 10, some 300, some int64Max ]

def pagDefaultVals : List Int := [ -5, 0, 1, 12, 500 ]
def pagMaxVals : List Int := [ -1, 0, 1, 10, 300 ]

def paginationLimitVectors : List (Option Int × Int × Int) :=
  pagReqVals.flatMap (fun r =>
    pagDefaultVals.flatMap (fun d =>
      pagMaxVals.map (fun m => (r, d, m))))

-- 7.8 Pagination Has-More Vectors
def pagFetchedVals : List Int :=
  [ int64Min, -1, 0, 1, 10, 11, 12, 13, 300, 301, int64Max ]

def pagLimitVals : List Int :=
  [ int64Min, 0, 1, 10, 12, 300, int64Max ]

def paginationMoreVectors : List (Int × Int) :=
  pagFetchedVals.flatMap (fun f => pagLimitVals.map (fun l => (f, l)))

-- ============================================================
-- 8. C3 Conformance Test Generator
-- ============================================================

private def pow10Nat : Nat → Nat
  | 0 => 1
  | n + 1 => 10 * pow10Nat n

private def emitQualityEntry (bs : List UInt8) : String :=
  match readQualityValue bs with
  | none =>
    "\t{ " ++ Emit.c3Bytes bs ++ ", false, 0, 1 },"
  | some dv =>
    "\t{ " ++ Emit.c3Bytes bs ++ ", true, " ++ toString dv.num ++ ", " ++ toString (pow10Nat dv.fracDigits) ++ " },"

private def emitAcceptEncodingEntry (p : List UInt8 × List UInt8) : String :=
  let (hdr, wanted) := p
  let exp := checkAcceptedEncodingWantsCoding hdr wanted
  "\t{ " ++ Emit.c3Bytes hdr ++ ", " ++ Emit.c3Bytes wanted ++ ", " ++ Emit.c3Bool exp ++ " },"

private def emitTokenListEntry (p : List UInt8 × List UInt8) : String :=
  let (commas, tok) := p
  let exp := checkListCarriesToken commas tok
  "\t{ " ++ Emit.c3Bytes commas ++ ", " ++ Emit.c3Bytes tok ++ ", " ++ Emit.c3Bool exp ++ " },"

private def padHeaderArray (xs : List (List UInt8)) (n : Nat) : String :=
  let padded := (xs ++ List.replicate n ([] : List UInt8)).take n
  "{ " ++ String.intercalate ", " (padded.map Emit.c3Bytes) ++ " }"

private def emitKeepAliveEntry (p : HttpVersion × List HeaderPair) : String :=
  let (ver, hs) := p
  let is11 := (ver == HttpVersion.http11)
  let exp := decideKeepAlive ver hs
  let names := padHeaderArray (hs.map (fun h => h.name)) 4
  let vals := padHeaderArray (hs.map (fun h => h.value)) 4
  "\t{ " ++ Emit.c3Bool is11 ++ ", " ++ toString hs.length ++ ", " ++ names ++ ", " ++ vals ++ ", " ++ Emit.c3Bool exp ++ " },"

private def emitFormDecodeEntry (bs : List UInt8) : String :=
  let exp := decodeFormTextSpan bs
  "\t{ " ++ Emit.c3Bytes bs ++ ", " ++ Emit.c3Bytes exp ++ " },"

private def emitQueryValueEntry (p : Option (List UInt8) × List UInt8) : String :=
  let (reqQ, name) := p
  let exp := getQueryValue reqQ name
  let isNull := reqQ.isNone
  let qBytes := reqQ.getD []
  let expFound := exp.isSome
  let expVal := exp.getD []
  "\t{ " ++ Emit.c3Bool isNull ++ ", " ++ Emit.c3Bytes qBytes ++ ", " ++ Emit.c3Bytes name ++ ", " ++ Emit.c3Bool expFound ++ ", " ++ Emit.c3Bytes expVal ++ " },"

private def emitPaginationLimitEntry (t : Option Int × Int × Int) : String :=
  let (req, d, m) := t
  let hasReq := req.isSome
  let reqVal := req.getD 0
  let exp := keepLimitWithinRange req d m
  "\t{ " ++ Emit.c3Bool hasReq ++ ", " ++ Emit.c3Long reqVal ++ ", " ++ Emit.c3Long d ++ ", " ++ Emit.c3Long m ++ ", " ++ Emit.c3Long exp ++ " },"

private def emitPaginationMoreEntry (p : Int × Int) : String :=
  let (f, l) := p
  let exp := checkMoreResults f l
  "\t{ " ++ Emit.c3Long f ++ ", " ++ Emit.c3Long l ++ ", " ++ Emit.c3Bool exp ++ " },"

private def renderC3ConformanceTest : String :=
  let lines : List String :=
    [ "module foundation::http;",
      "",
      "import std::collections::maybe;",
      "",
      "struct LeanNegotiationQualityVector",
      "{",
      "\tString input;",
      "\tbool expected_ok;",
      "\tulong expected_num;",
      "\tulong expected_den;",
      "}",
      "",
      "struct LeanNegotiationAcceptEncodingVector",
      "{",
      "\tString accepted_encoding;",
      "\tString wanted_coding;",
      "\tbool expected;",
      "}",
      "",
      "struct LeanNegotiationTokenListVector",
      "{",
      "\tString commas;",
      "\tString token;",
      "\tbool expected;",
      "}",
      "",
      "struct LeanNegotiationKeepAliveVector",
      "{",
      "\tbool is_http_1_1;",
      "\tint header_count;",
      "\tString[4] header_names;",
      "\tString[4] header_values;",
      "\tbool expected;",
      "}",
      "",
      "struct LeanNegotiationFormDecodeVector",
      "{",
      "\tString input;",
      "\tString expected;",
      "}",
      "",
      "struct LeanNegotiationQueryValueVector",
      "{",
      "\tbool is_null_request;",
      "\tString query_string;",
      "\tString name;",
      "\tbool expected_found;",
      "\tString expected_value;",
      "}",
      "",
      "struct LeanNegotiationPaginationLimitVector",
      "{",
      "\tbool has_requested_limit;",
      "\tlong requested_limit;",
      "\tlong default_limit;",
      "\tlong maximum_limit;",
      "\tlong expected;",
      "}",
      "",
      "struct LeanNegotiationPaginationMoreVector",
      "{",
      "\tlong fetched_count;",
      "\tlong limit;",
      "\tbool expected;",
      "}",
      "",
      "const LeanNegotiationQualityVector[" ++ toString qualityVectors.length ++ "] LEAN_NEGOTIATION_QUALITY_VECTORS = {",
      String.intercalate "\n" (qualityVectors.map emitQualityEntry),
      "};",
      "",
      "const LeanNegotiationAcceptEncodingVector[" ++ toString acceptEncodingVectors.length ++ "] LEAN_NEGOTIATION_ACCEPT_ENCODING_VECTORS = {",
      String.intercalate "\n" (acceptEncodingVectors.map emitAcceptEncodingEntry),
      "};",
      "",
      "const LeanNegotiationTokenListVector[" ++ toString tokenListVectors.length ++ "] LEAN_NEGOTIATION_TOKEN_LIST_VECTORS = {",
      String.intercalate "\n" (tokenListVectors.map emitTokenListEntry),
      "};",
      "",
      "const LeanNegotiationKeepAliveVector[" ++ toString keepAliveVectors.length ++ "] LEAN_NEGOTIATION_KEEP_ALIVE_VECTORS = {",
      String.intercalate "\n" (keepAliveVectors.map emitKeepAliveEntry),
      "};",
      "",
      "const LeanNegotiationFormDecodeVector[" ++ toString formDecodeVectors.length ++ "] LEAN_NEGOTIATION_FORM_DECODE_VECTORS = {",
      String.intercalate "\n" (formDecodeVectors.map emitFormDecodeEntry),
      "};",
      "",
      "const LeanNegotiationQueryValueVector[" ++ toString queryValueVectors.length ++ "] LEAN_NEGOTIATION_QUERY_VALUE_VECTORS = {",
      String.intercalate "\n" (queryValueVectors.map emitQueryValueEntry),
      "};",
      "",
      "const LeanNegotiationPaginationLimitVector[" ++ toString paginationLimitVectors.length ++ "] LEAN_NEGOTIATION_PAGINATION_LIMIT_VECTORS = {",
      String.intercalate "\n" (paginationLimitVectors.map emitPaginationLimitEntry),
      "};",
      "",
      "const LeanNegotiationPaginationMoreVector[" ++ toString paginationMoreVectors.length ++ "] LEAN_NEGOTIATION_PAGINATION_MORE_VECTORS = {",
      String.intercalate "\n" (paginationMoreVectors.map emitPaginationMoreEntry),
      "};",
      "",
      "fn void lean_negotiation_quality_conformance() @test",
      "{",
      "\tforeach (sz idx, vec : LEAN_NEGOTIATION_QUALITY_VECTORS)",
      "\t{",
      "\t\tdouble out_q = -1.0;",
      "\t\tbool ok = read_the_quality_value(vec.input, &out_q);",
      "\t\tassert(ok == vec.expected_ok, \"quality vector %d ok mismatch\", (int)idx);",
      "\t\tif (vec.expected_ok)",
      "\t\t{",
      "\t\t\tdouble expected_q = (double)vec.expected_num / (double)vec.expected_den;",
      "\t\t\tdouble diff = out_q - expected_q;",
      "\t\t\tif (diff < 0.0)",
      "\t\t\t{",
      "\t\t\t\tdiff = -diff;",
      "\t\t\t}",
      "\t\t\tassert(diff < 0.000000000001, \"quality vector %d value mismatch\", (int)idx);",
      "\t\t}",
      "\t\telse",
      "\t\t{",
      "\t\t\tassert(out_q == -1.0, \"quality vector %d out parameter mutated\", (int)idx);",
      "\t\t}",
      "\t}",
      "}",
      "",
      "fn void lean_negotiation_accept_encoding_conformance() @test",
      "{",
      "\t@pool()",
      "\t{",
      "\t\tforeach (sz idx, vec : LEAN_NEGOTIATION_ACCEPT_ENCODING_VECTORS)",
      "\t\t{",
      "\t\t\tbool actual = check_if_the_accepted_encoding_wants_the_coding(vec.accepted_encoding, vec.wanted_coding);",
      "\t\t\tassert(actual == vec.expected, \"accept_encoding vector %d mismatch\", (int)idx);",
      "\t\t}",
      "\t};",
      "}",
      "",
      "fn void lean_negotiation_token_list_conformance() @test",
      "{",
      "\tforeach (sz idx, vec : LEAN_NEGOTIATION_TOKEN_LIST_VECTORS)",
      "\t{",
      "\t\tbool actual = check_if_the_list_carries_the_token(vec.commas, vec.token);",
      "\t\tassert(actual == vec.expected, \"token_list vector %d mismatch\", (int)idx);",
      "\t}",
      "}",
      "",
      "fn void lean_negotiation_keep_alive_conformance() @test",
      "{",
      "\tforeach (sz idx, vec : LEAN_NEGOTIATION_KEEP_ALIVE_VECTORS)",
      "\t{",
      "\t\tHttpVersion ver = HttpVersion.HTTP_1_0;",
      "\t\tif (vec.is_http_1_1)",
      "\t\t{",
      "\t\t\tver = HttpVersion.HTTP_1_1;",
      "\t\t}",
      "\t\tHeaderPair[4] header_buf;",
      "\t\tsz count = 0;",
      "\t\tforeach (sz h_idx, h_name : vec.header_names)",
      "\t\t{",
      "\t\t\tif (h_idx < (sz)vec.header_count)",
      "\t\t\t{",
      "\t\t\t\theader_buf[count] = { .name = h_name, .header_value = vec.header_values[h_idx] };",
      "\t\t\t\tcount = count + 1;",
      "\t\t\t}",
      "\t\t}",
      "\t\tRequest req = { .http_version = ver, .header_pairs = header_buf[:count] };",
      "\t\tdecide_keep_alive(&req);",
      "\t\tassert(req.keep_alive == vec.expected, \"keep_alive vector %d mismatch\", (int)idx);",
      "\t}",
      "}",
      "",
      "fn void lean_negotiation_form_decode_conformance() @test",
      "{",
      "\t@pool()",
      "\t{",
      "\t\tforeach (sz idx, vec : LEAN_NEGOTIATION_FORM_DECODE_VECTORS)",
      "\t\t{",
      "\t\t\tString actual = decode_the_form_text_span(tmem, vec.input);",
      "\t\t\tassert(actual == vec.expected, \"form_decode vector %d mismatch\", (int)idx);",
      "\t\t}",
      "\t};",
      "}",
      "",
      "fn void lean_negotiation_query_value_conformance() @test",
      "{",
      "\t@pool()",
      "\t{",
      "\t\tforeach (sz idx, vec : LEAN_NEGOTIATION_QUERY_VALUE_VECTORS)",
      "\t\t{",
      "\t\t\tRequest req = { .query_string = vec.query_string, .arena = tmem };",
      "\t\t\tRequest* req_ptr = &req;",
      "\t\t\tif (vec.is_null_request)",
      "\t\t\t{",
      "\t\t\t\treq_ptr = null;",
      "\t\t\t}",
      "\t\t\tString? actual = get_the_query_value(req_ptr, vec.name);",
      "\t\t\tif (vec.expected_found)",
      "\t\t\t{",
      "\t\t\t\tassert(!@catch(actual), \"query_value vector %d expected found\", (int)idx);",
      "\t\t\t\tif (try val = actual)",
      "\t\t\t\t{",
      "\t\t\t\t\tassert(val == vec.expected_value, \"query_value vector %d value mismatch\", (int)idx);",
      "\t\t\t\t}",
      "\t\t\t}",
      "\t\t\telse",
      "\t\t\t{",
      "\t\t\t\tassert(@catch(actual) == REQUEST_ABSENT, \"query_value vector %d expected absent\", (int)idx);",
      "\t\t\t}",
      "\t\t}",
      "\t};",
      "}",
      "",
      "fn void lean_negotiation_pagination_limit_conformance() @test",
      "{",
      "\tforeach (sz idx, vec : LEAN_NEGOTIATION_PAGINATION_LIMIT_VECTORS)",
      "\t{",
      "\t\tMaybe{long} requested = maybe::EMPTY{long};",
      "\t\tif (vec.has_requested_limit)",
      "\t\t{",
      "\t\t\trequested = maybe::value{long}(vec.requested_limit);",
      "\t\t}",
      "\t\tlong actual = keep_the_result_limit_within_range(requested, vec.default_limit, vec.maximum_limit);",
      "\t\tassert(actual == vec.expected, \"pagination_limit vector %d mismatch\", (int)idx);",
      "\t}",
      "}",
      "",
      "fn void lean_negotiation_pagination_more_conformance() @test",
      "{",
      "\tforeach (sz idx, vec : LEAN_NEGOTIATION_PAGINATION_MORE_VECTORS)",
      "\t{",
      "\t\tbool actual = check_if_there_are_more_results(vec.fetched_count, vec.limit);",
      "\t\tassert(actual == vec.expected, \"pagination_more vector %d mismatch\", (int)idx);",
      "\t}",
      "}" ]
  String.intercalate "\n" lines ++ "\n"

def generated : List (String × String) :=
  [("lean_negotiation_conformance_test.c3", renderC3ConformanceTest)]

end HttpServerSpec.Negotiation
