import HttpServerSpec.Emit

namespace HttpServerSpec.RateWindow

open HttpServerSpec.Emit

/-!
  Formal model, declarative specifications, theorems, and conformance vector
  generator for `src/rate_limiter.c3` in `http_server_c3`:
  - Sliding-window `PermitBucket` advance, load, admission, and `Retry-After`
  - `PermitTable` stale-bucket eviction and ceiling behavior
  - Login throttle email key normalization (trim, 320-byte bound, ASCII lowercase)
    and login pair key construction (`<bucket_key>|<email_key>`)
  - Login failure window staleness, eviction, counting, blind latch, and thresholds
-/

-- ============================================================================
-- 1. Constants (mirroring src/rate_limiter.c3)
-- ============================================================================

def rateLimitWindowUs : Nat := 60000000
def rateLimitWindowNs : Int := 60000000000
def rateLimitTwoWindowsNs : Int := 120000000000
def rateLimitWindowSec : Int := 60
def rateLimitCeilingRetryAfter : Int := 61
def rateLimitMaximumBucketCount : Nat := 100000

def loginThrottleWindowNs : Int := 900000000000
def loginThrottleFailureLimit : Nat := 5
def loginThrottleEmailFailureLimit : Nat := 50
def loginThrottleMaximumTrackedEmails : Nat := 100000
def loginThrottleMaximumTrackedPairs : Nat := 100000
def loginThrottleMaximumEmailByteCount : Nat := 320
def loginThrottleMaxRetryAfter : Int := 901

def two52 : Nat := 4503599627370496
def two53 : Nat := 9007199254740992
def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807
def uint32Max : Nat := 4294967295
def int32Max : Int := 2147483647

-- Structural fuel-based log2 (kernel-reducible AND easily proved bounded)
def natLog2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + natLog2Aux fuel (n / 2)

def natLog2 (n : Nat) : Nat :=
  natLog2Aux (n + 1) n

theorem natLog2Aux_eq_of_le (fuel1 fuel2 n : Nat) (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) :
    natLog2Aux (fuel1 + 1) n = natLog2Aux (fuel2 + 1) n := by
  induction fuel1 generalizing fuel2 n with
  | zero =>
    have : n = 0 := by omega
    subst this
    cases fuel2 <;> simp [natLog2Aux]
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have : n = 0 := by omega
      subst this; simp [natLog2Aux]
    | succ f2 =>
      simp only [natLog2Aux]
      split
      · rfl
      · congr 1
        exact ih f2 (n / 2) (by omega) (by omega)

theorem pow_natLog2Aux_le (fuel n : Nat) (hn : 0 < n) (hfuel : n ≤ fuel) :
    2 ^ natLog2Aux (fuel + 1) n ≤ n := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
    rw [natLog2Aux]
    by_cases hlt : n < 2
    · simp only [hlt, ↓reduceIte]
      have : n = 1 := by omega
      subst this; decide
    · simp only [hlt, ↓reduceIte]
      have hpos : 0 < n / 2 := by omega
      have hle : n / 2 ≤ f := by omega
      have ih1 := ih (n / 2) hpos hle
      rw [Nat.add_comm, Nat.pow_succ]
      omega

theorem lt_pow_succ_natLog2Aux (fuel n : Nat) (hfuel : n ≤ fuel) :
    n < 2 ^ (natLog2Aux (fuel + 1) n + 1) := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; decide
  | succ f ih =>
    rw [natLog2Aux]
    by_cases hlt : n < 2
    · simp only [hlt, ↓reduceIte, Nat.zero_add, Nat.pow_one]
    · simp only [hlt, ↓reduceIte]
      have hle : n / 2 ≤ f := by omega
      have ih1 := ih (n / 2) hle
      rw [show 1 + natLog2Aux (f + 1) (n / 2) + 1 = (natLog2Aux (f + 1) (n / 2) + 1) + 1 by omega, Nat.pow_succ]
      omega

theorem pow_natLog2_le (n : Nat) (hn : 0 < n) : 2 ^ natLog2 n ≤ n :=
  pow_natLog2Aux_le n n hn (Nat.le_refl n)

theorem lt_pow_succ_natLog2 (n : Nat) : n < 2 ^ (natLog2 n + 1) :=
  lt_pow_succ_natLog2Aux n n (Nat.le_refl n)

theorem natLog2_lt_of_lt_pow {n k : Nat} (hk : 0 < k) (hn : n < 2 ^ k) : natLog2 n < k := by
  by_cases hle : k ≤ natLog2 n
  · exfalso
    by_cases hz : n = 0
    · subst hz; simp [natLog2, natLog2Aux] at hle; omega
    · have hp : 2 ^ k ≤ 2 ^ natLog2 n := Nat.pow_le_pow_right (by decide) hle
      have hl : 2 ^ natLog2 n ≤ n := pow_natLog2_le n (by omega)
      omega
  · omega

-- ============================================================================
-- 2. Pure IEEE-754 Binary64 (F64) Model over Nat / Int
-- ============================================================================

inductive F64 where
  | zero (neg : Bool)
  | finite (neg : Bool) (sig : Nat) (exp : Int)
  | inf (neg : Bool)
  | nan
  deriving DecidableEq, Repr

def f64Zero : F64 := .zero false
def f64One : F64 := .finite false two52 (-52)

def f64IsNonNeg : F64 → Bool
  | .zero _ => true
  | .finite neg _ _ => !neg
  | .inf neg => !neg
  | .nan => false

def f64IsFinite : F64 → Bool
  | .zero _ => true
  | .finite _ _ _ => true
  | _ => false

def f64ExpLe (bound : Int) : F64 → Bool
  | .zero _ => true
  | .finite _ sig exp => 0 < sig ∧ sig < two53 ∧ exp ≤ bound
  | .inf _ => false
  | .nan => false

def roundFinalize (neg : Bool) (q3 : Nat) (e3 : Int) : F64 :=
  if e3 > 971 then
    .inf neg
  else if q3 == 0 then
    .zero neg
  else if q3 ≥ two53 then
    .inf neg
  else
    .finite neg q3 e3

def roundFinish (neg : Bool) (e1 : Int) (q1 r1 den0 : Nat) : F64 :=
  let twiceR := r1 * 2
  let roundUp := twiceR > den0 ∨ (twiceR == den0 ∧ q1 % 2 == 1)
  let q2 := if roundUp then q1 + 1 else q1
  let (q3, e3) :=
    if q2 == two53 then (two52, e1 + 1) else (q2, e1)
  roundFinalize neg q3 e3

def roundStep (neg : Bool) (e0 : Int) (num0 den0 : Nat) : F64 :=
  let q0 := num0 / den0
  let r0 := num0 % den0
  if q0 < two52 ∧ e0 > -1074 then
    let num' := num0 <<< 1
    roundFinish neg (e0 - 1) (num' / den0) (num' % den0) den0
  else
    roundFinish neg e0 q0 r0 den0

def roundRatio (neg : Bool) (num den : Nat) (exp : Int) : F64 :=
  if num == 0 then
    .zero neg
  else if den == 0 then
    .inf neg
  else
    let diff : Int := (natLog2 num : Int) - (natLog2 den : Int)
    let e0 : Int := max (-1074) (exp + diff - 52)
    let s0 : Int := exp - e0
    let num0 := if s0 ≥ 0 then num <<< s0.toNat else num
    let den0 := if s0 ≥ 0 then den else den <<< (-s0).toNat
    roundStep neg e0 num0 den0

def f64OfInt (i : Int) : F64 :=
  if i == 0 then f64Zero
  else roundRatio (i < 0) i.natAbs 1 0

def f64OfNat (n : Nat) : F64 :=
  f64OfInt (n : Int)

def f64Neg : F64 → F64
  | .zero neg => .zero (!neg)
  | .finite neg s e => .finite (!neg) s e
  | .inf neg => .inf (!neg)
  | .nan => .nan

def f64Mul (a b : F64) : F64 :=
  match a, b with
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .zero _ => .nan
  | .zero _, .inf _ => .nan
  | .inf na, .inf nb => .inf (na != nb)
  | .inf na, .finite nb _ _ => .inf (na != nb)
  | .finite na _ _, .inf nb => .inf (na != nb)
  | .zero na, .zero nb => .zero (na != nb)
  | .zero na, .finite nb _ _ => .zero (na != nb)
  | .finite na _ _, .zero nb => .zero (na != nb)
  | .finite na sa ea, .finite nb sb eb =>
    roundRatio (na != nb) (sa * sb) 1 (ea + eb)

def f64Div (a b : F64) : F64 :=
  match a, b with
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .zero _, .zero _ => .nan
  | .inf na, .zero nb => .inf (na != nb)
  | .finite na _ _, .zero nb => .inf (na != nb)
  | .zero na, .inf nb => .zero (na != nb)
  | .zero na, .finite nb _ _ => .zero (na != nb)
  | .finite na _ _, .inf nb => .zero (na != nb)
  | .inf na, .finite nb _ _ => .inf (na != nb)
  | .finite na sa ea, .finite nb sb eb =>
    roundRatio (na != nb) sa sb (ea - eb)

def f64Add (a b : F64) : F64 :=
  match a, b with
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf na, .inf nb => if na == nb then .inf na else .nan
  | .inf na, _ => .inf na
  | _, .inf nb => .inf nb
  | .zero na, .zero nb => .zero (na && nb)
  | .zero _, x => x
  | x, .zero _ => x
  | .finite na sa ea, .finite nb sb eb =>
    let (na', sa', ea', nb', sb', eb') :=
      if ea < eb then (nb, sb, eb, na, sa, ea) else (na, sa, ea, nb, sb, eb)
    let shift := ea' - eb'
    let (baseE, va, vb) :=
      if shift > 60 then
        (ea' - 56, sa' <<< 56, 1)
      else
        (eb', sa' <<< shift.toNat, sb')
    if na' == nb' then
      roundRatio na' (va + vb) 1 baseE
    else if va == vb then
      f64Zero
    else if va > vb then
      roundRatio na' (va - vb) 1 baseE
    else
      roundRatio nb' (vb - va) 1 baseE

def f64Sub (a b : F64) : F64 :=
  f64Add a (f64Neg b)

def f64MagLt (sa : Nat) (ea : Int) (sb : Nat) (eb : Int) : Bool :=
  let (va, vb) :=
    if ea ≥ eb then
      if ea - eb > 60 then (1, 0) else (sa <<< (ea - eb).toNat, sb)
    else
      if eb - ea > 60 then (0, 1) else (sa, sb <<< (eb - ea).toNat)
  va < vb

def f64MagEq (sa : Nat) (ea : Int) (sb : Nat) (eb : Int) : Bool :=
  let (va, vb) :=
    if ea ≥ eb then
      if ea - eb > 60 then (1, 0) else (sa <<< (ea - eb).toNat, sb)
    else
      if eb - ea > 60 then (0, 1) else (sa, sb <<< (eb - ea).toNat)
  va == vb

def f64Lt (a b : F64) : Bool :=
  match a, b with
  | .nan, _ => false
  | _, .nan => false
  | .zero _, .zero _ => false
  | .zero _, .finite nb _ _ => !nb
  | .zero _, .inf nb => !nb
  | .finite na _ _, .zero _ => na
  | .inf na, .zero _ => na
  | .inf true, .inf false => true
  | .inf true, .finite _ _ _ => true
  | .finite _ _ _, .inf false => true
  | .inf _, .inf _ => false
  | .inf false, _ => false
  | _, .inf true => false
  | .finite na sa ea, .finite nb sb eb =>
    if na != nb then na
    else if na then f64MagLt sb eb sa ea
    else f64MagLt sa ea sb eb

def f64Le (a b : F64) : Bool :=
  match a, b with
  | .nan, _ => false
  | _, .nan => false
  | .zero _, .zero _ => true
  | .finite na sa ea, .finite nb sb eb =>
    if na == nb ∧ f64MagEq sa ea sb eb then true
    else f64Lt a b
  | .inf na, .inf nb => (na == nb) || na
  | _, _ => f64Lt a b

def f64Max (a b : F64) : F64 :=
  match a, b with
  | .nan, _ => b
  | _, .nan => a
  | _, _ => if f64Le a b then b else a

def f64Min (a b : F64) : F64 :=
  match a, b with
  | .nan, _ => b
  | _, .nan => a
  | _, _ => if f64Le a b then a else b

def f64Clamp (x lo hi : F64) : F64 :=
  f64Max lo (f64Min x hi)

def f64ToIntTrunc (x : F64) : Int :=
  match x with
  | .zero _ => 0
  | .finite neg sig exp =>
    let mag : Int :=
      if exp ≥ 0 then
        if exp ≤ 64 then ((sig <<< exp.toNat : Nat) : Int)
        else ((sig <<< 64 : Nat) : Int)
      else
        let sh := (-exp).toNat
        if sh ≥ 64 then 0 else ((sig >>> sh : Nat) : Int)
    if neg then -mag else mag
  | .inf _ => 0
  | .nan => 0

def f64ToBits (x : F64) : UInt64 :=
  match x with
  | .zero neg => if neg then ((1 : UInt64) <<< 63) else 0
  | .inf neg => (if neg then ((1 : UInt64) <<< 63) else 0) ||| ((0x7ff : UInt64) <<< 52)
  | .nan => 0x7ff8000000000000
  | .finite neg sig exp =>
    let signBit : UInt64 := if neg then ((1 : UInt64) <<< 63) else 0
    if sig < two52 then
      signBit ||| sig.toUInt64
    else
      let bExp : UInt64 := (exp + 1075).toNat.toUInt64
      let mant : UInt64 := (sig - two52).toUInt64
      signBit ||| (bExp <<< 52) ||| mant

-- Basic F64 theorems
theorem f64ExpLe_isFinite {b : Int} {x : F64} (h : f64ExpLe b x = true) :
    f64IsFinite x = true := by
  cases x <;> simp [f64ExpLe, f64IsFinite] at h ⊢

theorem f64ExpLe_mono {b1 b2 : Int} {x : F64} (h12 : b1 ≤ b2) (h : f64ExpLe b1 x = true) :
    f64ExpLe b2 x = true := by
  cases x with
  | zero _ => rfl
  | finite neg sig exp =>
    simp only [f64ExpLe, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, h.2.1, by omega⟩
  | inf _ => simp [f64ExpLe] at h
  | nan => simp [f64ExpLe] at h

theorem roundFinalize_nonneg (q3 : Nat) (e3 : Int) :
    f64IsNonNeg (roundFinalize false q3 e3) = true := by
  unfold roundFinalize
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem roundFinish_nonneg (e1 : Int) (q1 r1 den0 : Nat) :
    f64IsNonNeg (roundFinish false e1 q1 r1 den0) = true := by
  unfold roundFinish
  dsimp only
  split <;> exact roundFinalize_nonneg _ _

theorem roundStep_nonneg (e0 : Int) (num0 den0 : Nat) :
    f64IsNonNeg (roundStep false e0 num0 den0) = true := by
  unfold roundStep
  dsimp only
  split <;> exact roundFinish_nonneg _ _ _ _

theorem roundRatio_nonneg (num den : Nat) (exp : Int) :
    f64IsNonNeg (roundRatio false num den exp) = true := by
  unfold roundRatio
  split
  · rfl
  · split
    · rfl
    · exact roundStep_nonneg _ _ _

theorem roundFinalize_expLe (neg : Bool) (q3 : Nat) (e3 bound : Int)
    (hq : q3 < two53) (he : e3 ≤ bound) (hbound : bound ≤ 971) :
    f64ExpLe bound (roundFinalize neg q3 e3) = true := by
  unfold roundFinalize
  have hnot : ¬(e3 > 971) := by omega
  have hnotq : ¬(q3 ≥ two53) := by omega
  simp only [hnot, hnotq, ↓reduceIte]
  split
  · rfl
  · next hnz =>
    have hpos : 0 < q3 := by
      have : q3 ≠ 0 := by intro h; apply hnz; simp [h]
      omega
    simp only [f64ExpLe, decide_eq_true_eq]
    exact ⟨hpos, hq, he⟩

theorem roundFinish_expLe (neg : Bool) (e1 : Int) (q1 r1 den0 : Nat) (bound : Int)
    (hq : q1 < two53) (he1 : e1 + 1 ≤ bound) (hbound : bound ≤ 971) :
    f64ExpLe bound (roundFinish neg e1 q1 r1 den0) = true := by
  unfold roundFinish
  dsimp only
  by_cases hup : r1 * 2 > den0 ∨ r1 * 2 == den0 ∧ q1 % 2 == 1
  · simp only [hup, ↓reduceIte]
    by_cases heq : q1 + 1 == two53
    · simp only [heq, ↓reduceIte]
      exact roundFinalize_expLe neg two52 (e1 + 1) bound (by decide) he1 hbound
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : q1 + 1 ≠ two53 := by intro h; apply heq; simp [h]
      exact roundFinalize_expLe neg (q1 + 1) e1 bound (by omega) (by omega) hbound
  · simp only [hup, ↓reduceIte]
    have heq : (q1 == two53) = false := by simp; omega
    simp only [heq, Bool.false_eq_true, ↓reduceIte]
    exact roundFinalize_expLe neg q1 e1 bound hq (by omega) hbound

theorem roundStep_lt_two53 (neg : Bool) (e0 : Int) (num0 den0 : Nat) (bound : Int)
    (hden : 0 < den0) (hnum : num0 < two53 * den0)
    (he0 : e0 + 1 ≤ bound) (hbound : bound ≤ 971) :
    f64ExpLe bound (roundStep neg e0 num0 den0) = true := by
  unfold roundStep
  dsimp only
  have hnum' : num0 < den0 * two53 := by rw [Nat.mul_comm]; exact hnum
  have hq0_lt : num0 / den0 < two53 := Nat.div_lt_of_lt_mul hnum'
  split
  · next h =>
    have h1 : num0 / den0 < two52 := h.1
    have h2 : num0 < two52 * den0 := by
      have hdm := Nat.div_add_mod num0 den0
      have hmod : num0 % den0 < den0 := Nat.mod_lt num0 hden
      have : den0 * (num0 / den0) ≤ den0 * (two52 - 1) := Nat.mul_le_mul_left den0 (by omega)
      simp only [two52] at *
      omega
    have hsh : num0 <<< 1 = num0 * 2 := by simp [Nat.shiftLeft_eq]
    have hq' : (num0 <<< 1) / den0 < two53 := by
      rw [hsh]
      apply Nat.div_lt_of_lt_mul
      simp only [two52, two53] at *
      omega
    exact roundFinish_expLe neg (e0 - 1) _ _ den0 bound hq' (by omega) hbound
  · exact roundFinish_expLe neg e0 _ _ den0 bound hq0_lt he0 hbound

theorem roundRatio_expLe (neg : Bool) (num den : Nat) (exp bound : Int)
    (hden : 0 < den)
    (hexp : exp + (natLog2 num : Int) - (natLog2 den : Int) - 51 ≤ bound)
    (hlo : -1073 ≤ bound) (hbound : bound ≤ 971) :
    f64ExpLe bound (roundRatio neg num den exp) = true := by
  unfold roundRatio
  split
  · rfl
  · split
    · next hz =>
      have : den = 0 := by simpa using hz
      omega
    · next hnum0 hden0 =>
      have hnum_pos : 0 < num := by
        have : num ≠ 0 := by simpa using hnum0
        omega
      dsimp only
      have hnum_lt : num < 2 ^ (natLog2 num + 1) := lt_pow_succ_natLog2 num
      have hden_ge : 2 ^ natLog2 den ≤ den := pow_natLog2_le den hden
      have hden_pos0 : 0 < (if exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52) ≥ 0
          then den else den <<< (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat) := by
        split
        · exact hden
        · rw [Nat.shiftLeft_eq]
          exact Nat.mul_pos hden (Nat.pow_pos (by decide))
      have hnum_lt0 : (if exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52) ≥ 0
          then num <<< (exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)).toNat else num) <
          two53 * (if exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52) ≥ 0
          then den else den <<< (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat) := by
        split
        · next hs =>
          have hs_nat : (exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)).toNat + natLog2 num + 1 ≤ 53 + natLog2 den := by
            omega
          rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ (natLog2 num + 1) * 2 ^ (exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)).toNat ≤ 2 ^ (53 + natLog2 den) := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : num * 2 ^ (exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)).toNat <
              2 ^ (natLog2 num + 1) * 2 ^ (exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)).toNat :=
            Nat.mul_lt_mul_of_pos_right hnum_lt (Nat.pow_pos (by decide))
          have h2 : two53 * den ≥ 2 ^ 53 * 2 ^ natLog2 den := by
            have : two53 = 2 ^ 53 := by decide
            rw [this]
            exact Nat.mul_le_mul_left _ hden_ge
          have hpow2 : 2 ^ (53 + natLog2 den) = 2 ^ 53 * 2 ^ natLog2 den := Nat.pow_add 2 53 (natLog2 den)
          omega
        · next hs =>
          have hs_neg : (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat + natLog2 den + 53 ≥ natLog2 num + 1 := by
            omega
          rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ (natLog2 num + 1) ≤ 2 ^ (53 + (natLog2 den + (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow2 : 2 ^ (53 + (natLog2 den + (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat)) =
              2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat) := by
            rw [Nat.pow_add, Nat.pow_add]
          have hden_mul : 2 ^ natLog2 den * 2 ^ (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat ≤
              den * 2 ^ (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat :=
            Nat.mul_le_mul_right _ hden_ge
          have htwo : two53 = 2 ^ 53 := by decide
          have hmul_two : two53 * (den * 2 ^ (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat) ≥
              2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-(exp - max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52))).toNat) := by
            rw [htwo]
            exact Nat.mul_le_mul_left _ hden_mul
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnum_lt hpow) (by rw [hpow2]; exact hmul_two)
      have he0_bound : max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52) + 1 ≤ bound := by
        omega
      exact roundStep_lt_two53 neg _ _ _ bound hden_pos0 hnum_lt0 he0_bound hbound

theorem f64Max_zero_right_nonneg (x : F64) (hx : x ≠ .nan) :
    f64IsNonNeg (f64Max x f64Zero) = true := by
  cases x with
  | zero neg =>
    simp [f64Max, f64Le, f64Zero, f64IsNonNeg]
  | finite neg sig exp =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.finite neg sig exp) (.zero false) = true
    · simp [hle, f64IsNonNeg]
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, f64IsNonNeg]
      cases neg
      · rfl
      · exfalso; apply hle; simp [f64Le, f64Lt]
  | inf neg =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.inf neg) (.zero false) = true
    · simp [hle, f64IsNonNeg]
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, f64IsNonNeg]
      cases neg
      · rfl
      · exfalso; apply hle; simp [f64Le, f64Lt]
  | nan => exact absurd rfl hx

theorem f64Max_zero_right_expLe (x : F64) (bound : Int) (hx : f64ExpLe bound x = true) :
    f64ExpLe bound (f64Max x f64Zero) = true := by
  cases x with
  | zero _ => simp [f64Max, f64Le, f64Zero, f64ExpLe]
  | finite neg sig exp =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.finite neg sig exp) (.zero false) = true
    · simp [hle, f64ExpLe]
    · simp [hle, hx]
  | inf _ => simp [f64ExpLe] at hx
  | nan => simp [f64ExpLe] at hx

theorem f64Max_zero_left_nonneg (x : F64) (hx : x ≠ .nan) :
    f64IsNonNeg (f64Max f64Zero x) = true := by
  cases x with
  | zero neg =>
    simp [f64Max, f64Le, f64Zero, f64IsNonNeg]
  | finite neg sig exp =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.zero false) (.finite neg sig exp) = true
    · simp only [hle, ↓reduceIte, f64IsNonNeg]
      cases neg
      · rfl
      · exfalso; simp [f64Le, f64Lt] at hle
    · simp [hle, f64IsNonNeg]
  | inf neg =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.zero false) (.inf neg) = true
    · simp only [hle, ↓reduceIte, f64IsNonNeg]
      cases neg
      · rfl
      · exfalso; simp [f64Le, f64Lt] at hle
    · simp [hle, f64IsNonNeg]
  | nan => exact absurd rfl hx

theorem f64Max_zero_left_expLe (x : F64) (bound : Int) (hx : f64ExpLe bound x = true) :
    f64ExpLe bound (f64Max f64Zero x) = true := by
  cases x with
  | zero _ => simp [f64Max, f64Le, f64Zero, f64ExpLe]
  | finite neg sig exp =>
    simp only [f64Max, f64Zero]
    by_cases hle : f64Le (.zero false) (.finite neg sig exp) = true
    · simp [hle, hx]
    · simp [hle, f64ExpLe]
  | inf _ => simp [f64ExpLe] at hx
  | nan => simp [f64ExpLe] at hx

theorem f64Clamp_zero_one_finite (x : F64) :
    f64IsFinite (f64Clamp x f64Zero f64One) = true := by
  cases x with
  | nan => decide
  | zero neg =>
    unfold f64Clamp f64Min f64Max
    simp only [f64One, f64Zero]
    by_cases h1 : f64Le (.zero neg) (.finite false two52 (-52)) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : f64Le (.zero false) (.zero neg) = true <;> simp [h2, f64IsFinite]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : f64Le (.zero false) (.finite false two52 (-52)) = true <;> simp [h2, f64IsFinite]
  | finite neg sig exp =>
    unfold f64Clamp f64Min f64Max
    simp only [f64One, f64Zero]
    by_cases h1 : f64Le (.finite neg sig exp) (.finite false two52 (-52)) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : f64Le (.zero false) (.finite neg sig exp) = true <;> simp [h2, f64IsFinite]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : f64Le (.zero false) (.finite false two52 (-52)) = true <;> simp [h2, f64IsFinite]
  | inf neg =>
    cases neg <;> decide

theorem f64Clamp_zero_one_nonneg (x : F64) :
    f64IsNonNeg (f64Clamp x f64Zero f64One) = true := by
  unfold f64Clamp
  have hmin : f64Min x f64One ≠ .nan := by
    cases x with
    | nan => simp [f64Min, f64One]
    | zero neg =>
      simp only [f64Min, f64One]
      by_cases hle : f64Le (.zero neg) (.finite false two52 (-52)) = true <;> simp [hle]
    | finite neg sig exp =>
      simp only [f64Min, f64One]
      by_cases hle : f64Le (.finite neg sig exp) (.finite false two52 (-52)) = true <;> simp [hle]
    | inf neg =>
      simp only [f64Min, f64One]
      by_cases hle : f64Le (.inf neg) (.finite false two52 (-52)) = true <;> simp [hle]
  exact f64Max_zero_left_nonneg (f64Min x f64One) hmin

theorem f64Clamp_zero_one_expLe (x : F64) (hx : f64ExpLe 500 x = true) :
    f64ExpLe 0 (f64Clamp x f64Zero f64One) = true := by
  cases x with
  | zero neg => cases neg <;> decide
  | finite neg sig exp =>
    have hse : 0 < sig ∧ sig < two53 := by
      simp only [f64ExpLe, decide_eq_true_eq] at hx
      exact ⟨hx.1, hx.2.1⟩
    unfold f64Clamp f64Min f64Max
    simp only [f64One, f64Zero]
    by_cases h1 : f64Le (.finite neg sig exp) (.finite false two52 (-52)) = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : f64Le (.zero false) (.finite neg sig exp) = true
      · simp only [h2, ↓reduceIte, f64ExpLe, decide_eq_true_eq]
        refine ⟨hse.1, hse.2, ?_⟩
        have hneg : neg = false := by
          cases neg
          · rfl
          · exfalso; simp [f64Le, f64Lt] at h2
        subst hneg
        by_cases hexp : exp ≤ 0
        · exact hexp
        · exfalso
          have hle_false : f64Le (.finite false sig exp) (.finite false two52 (-52)) = false := by
            simp only [f64Le, f64Lt, f64MagEq, f64MagLt]
            by_cases h60 : exp - (-52) > 60
            · have hge : exp ≥ -52 := by omega
              have hgt60 : 60 < exp + 52 := by omega
              simp [hge, hgt60]
            · have hge : exp ≥ -52 := by omega
              have hle60 : ¬(60 < exp + 52) := by omega
              have hlt_pow : two52 < sig <<< (exp + 52).toNat := by
                rw [Nat.shiftLeft_eq]
                have hp : 2 ^ 53 ≤ 2 ^ (exp + 52).toNat :=
                  Nat.pow_le_pow_right (by decide) (by omega)
                have : two52 < 2 ^ 53 := by decide
                have h1p : 1 ≤ sig := hse.1
                have hmul : 1 * 2 ^ 53 ≤ sig * 2 ^ (exp + 52).toNat :=
                  Nat.mul_le_mul h1p hp
                omega
              have hne : (sig <<< (exp + 52).toNat == two52) = false := by
                simp; omega
              have hnlt : (sig <<< (exp + 52).toNat < two52) = false := by
                simp; omega
              simp [hge, hle60, hne, hnlt]
          rw [h1] at hle_false
          cases hle_false
      · simp [h2, f64ExpLe]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have h01 : f64Le (.zero false) (.finite false two52 (-52)) = true := by decide
      simp only [h01, ↓reduceIte, f64ExpLe, decide_eq_true_eq]
      decide
  | inf _ => simp [f64ExpLe] at hx
  | nan => simp [f64ExpLe] at hx

theorem f64ToIntTrunc_nonneg (x : F64) (hnn : f64IsNonNeg x = true) :
    0 ≤ f64ToIntTrunc x := by
  cases x with
  | zero neg => simp [f64ToIntTrunc]
  | finite neg sig exp =>
    have hneg : neg = false := by simpa [f64IsNonNeg] using hnn
    subst hneg
    simp only [f64ToIntTrunc, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · exact Int.natCast_nonneg _
      · exact Int.natCast_nonneg _
    · split
      · omega
      · exact Int.natCast_nonneg _
  | inf neg => simp [f64ToIntTrunc]
  | nan => simp [f64ToIntTrunc]

theorem f64ToIntTrunc_lt_int64Max (x : F64) (hnn : f64IsNonNeg x = true)
    (hb : f64ExpLe 9 x = true) :
    f64ToIntTrunc x < int64Max := by
  cases x with
  | zero _ => simp [f64ToIntTrunc, int64Max]
  | finite neg sig exp =>
    have hneg : neg = false := by simpa [f64IsNonNeg] using hnn
    subst hneg
    have hse : 0 < sig ∧ sig < two53 ∧ exp ≤ 9 := by simpa [f64ExpLe] using hb
    simp only [f64ToIntTrunc, Bool.false_eq_true, ↓reduceIte]
    split
    · next hge =>
      have hexp : exp ≤ 9 := hse.2.2
      have h64 : exp ≤ 64 := by omega
      simp only [h64, ↓reduceIte]
      have hpow : 2 ^ exp.toNat ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      have hm : sig <<< exp.toNat < two53 * 2 ^ 9 + 1 := by
        rw [Nat.shiftLeft_eq]
        have hpos : 0 < 2 ^ exp.toNat := Nat.pow_pos (by decide)
        have h1 : sig * 2 ^ exp.toNat < two53 * 2 ^ exp.toNat :=
          Nat.mul_lt_mul_of_pos_right hse.2.1 hpos
        have h2 : two53 * 2 ^ exp.toNat ≤ two53 * 2 ^ 9 := Nat.mul_le_mul_left two53 hpow
        omega
      simp only [two53, int64Max] at *
      omega
    · next hlt =>
      split
      · simp [int64Max]
      · have hle : sig >>> (-exp).toNat ≤ sig := Nat.shiftRight_le sig _
        simp only [two53, int64Max] at *
        omega
  | inf _ => simp [f64ExpLe] at hb
  | nan => simp [f64ExpLe] at hb

theorem f64OfNat_nonneg (n : Nat) : f64IsNonNeg (f64OfNat n) = true := by
  unfold f64OfNat f64OfInt
  split
  · rfl
  · have hlt : ¬((n : Int) < 0) := by omega
    simp only [decide_eq_false hlt]
    exact roundRatio_nonneg _ _ _

theorem f64OfNat_expLe (n : Nat) (hn : n < 2 ^ 32) :
    f64ExpLe 0 (f64OfNat n) = true := by
  unfold f64OfNat f64OfInt
  split
  · rfl
  · have hna : (n : Int).natAbs = n := Int.natAbs_natCast n
    have hlog : natLog2 n < 32 := natLog2_lt_of_lt_pow (by decide) hn
    have h1 : natLog2 1 = 0 := by decide
    apply roundRatio_expLe _ _ _ 0 0 (by decide) _ (by decide) (by decide)
    rw [hna, h1]; omega

theorem f64OfInt_expLe (i : Int) (hi : i.natAbs < 2 ^ 63) :
    f64ExpLe 12 (f64OfInt i) = true := by
  unfold f64OfInt
  split
  · rfl
  · have hlog : natLog2 i.natAbs < 63 := natLog2_lt_of_lt_pow (by decide) hi
    have h1 : natLog2 1 = 0 := by decide
    apply roundRatio_expLe _ _ _ 0 12 (by decide) _ (by decide) (by decide)
    rw [h1]; omega

theorem roundFinish_normal (neg : Bool) (e1 : Int) (q1 r1 den0 : Nat)
    (hqLo : two52 ≤ q1) (hqHi : q1 < two53)
    (heLo : -1074 ≤ e1) (heHi : e1 ≤ 970) :
    ∃ sig exp, roundFinish neg e1 q1 r1 den0 = .finite neg sig exp ∧
      two52 ≤ sig ∧ sig < two53 ∧ e1 ≤ exp ∧ exp ≤ e1 + 1 := by
  unfold roundFinish
  dsimp only
  by_cases hup : r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  · simp only [hup, ↓reduceIte]
    by_cases heq : q1 + 1 = two53
    · have heq' : (q1 + 1 == two53) = true := by simp [heq]
      simp only [heq', ↓reduceIte]
      refine ⟨two52, e1 + 1, ?_, Nat.le_refl _, by decide, by omega, by omega⟩
      unfold roundFinalize
      have h1 : ¬(e1 + 1 > 971) := by omega
      have h2 : (two52 == 0) = false := by decide
      have h3 : ¬(two52 ≥ two53) := by decide
      simp [h1, h2, h3]
    · have heq' : (q1 + 1 == two53) = false := by simp [heq]
      simp only [heq', Bool.false_eq_true, ↓reduceIte]
      refine ⟨q1 + 1, e1, ?_, by omega, by omega, by omega, by omega⟩
      unfold roundFinalize
      have h1 : ¬(e1 > 971) := by omega
      have h2 : (q1 + 1 == 0) = false := by simp
      have h3 : ¬(q1 + 1 ≥ two53) := by omega
      simp [h1, h2, h3]
  · simp only [hup, ↓reduceIte]
    have heq' : (q1 == two53) = false := by simp; omega
    simp only [heq', Bool.false_eq_true, ↓reduceIte]
    refine ⟨q1, e1, ?_, hqLo, hqHi, by omega, by omega⟩
    unfold roundFinalize
    have h1 : ¬(e1 > 971) := by omega
    have h2 : (q1 == 0) = false := by simp; simp only [two52] at hqLo; omega
    have h3 : ¬(q1 ≥ two53) := by omega
    simp [h1, h2, h3]

theorem roundStep_normal (neg : Bool) (e0 : Int) (num0 den0 : Nat)
    (hden : 0 < den0) (hnumLo : two52 * den0 ≤ num0 * 2) (hnumHi : num0 < two53 * den0)
    (he0Lo : -1073 ≤ e0) (he0Hi : e0 ≤ 970) :
    ∃ sig exp, roundStep neg e0 num0 den0 = .finite neg sig exp ∧
      two52 ≤ sig ∧ sig < two53 ∧ e0 - 1 ≤ exp ∧ exp ≤ e0 + 1 := by
  unfold roundStep
  dsimp only
  have hnum' : num0 < den0 * two53 := by rw [Nat.mul_comm]; exact hnumHi
  have hq0_lt : num0 / den0 < two53 := Nat.div_lt_of_lt_mul hnum'
  split
  · next hcond =>
    have hsh : num0 <<< 1 = num0 * 2 := by simp [Nat.shiftLeft_eq]
    have hq1_lo : two52 ≤ (num0 <<< 1) / den0 := by
      rw [hsh]
      exact (Nat.le_div_iff_mul_le hden).mpr hnumLo
    have h2 : num0 < two52 * den0 := by
      have hdm := Nat.div_add_mod num0 den0
      have hmod : num0 % den0 < den0 := Nat.mod_lt num0 hden
      have : den0 * (num0 / den0) ≤ den0 * (two52 - 1) := Nat.mul_le_mul_left den0 (by omega)
      simp only [two52] at *
      omega
    have hq1_hi : (num0 <<< 1) / den0 < two53 := by
      rw [hsh]; apply Nat.div_lt_of_lt_mul; simp only [two52, two53] at *; omega
    obtain ⟨sig, exp, heq, hs1, hs2, he1, he2⟩ :=
      roundFinish_normal neg (e0 - 1) ((num0 <<< 1) / den0) ((num0 <<< 1) % den0) den0 hq1_lo hq1_hi (by omega) (by omega)
    exact ⟨sig, exp, heq, hs1, hs2, by omega, by omega⟩
  · next hcond =>
    have hq0_ge : two52 ≤ num0 / den0 := by
      by_cases hlt : num0 / den0 < two52
      · exfalso; apply hcond; exact ⟨hlt, by omega⟩
      · omega
    obtain ⟨sig, exp, heq, hs1, hs2, he1, he2⟩ :=
      roundFinish_normal neg e0 (num0 / den0) (num0 % den0) den0 hq0_ge hq0_lt (by omega) he0Hi
    exact ⟨sig, exp, heq, hs1, hs2, by omega, by omega⟩

theorem f64OfNat_normal (n : Nat) (hlo : 1 ≤ n) (hhi : n < 2 ^ 32) :
    ∃ sig exp, f64OfNat n = .finite false sig exp ∧
      two52 ≤ sig ∧ sig < two53 ∧ -53 ≤ exp ∧ exp ≤ 0 := by
  unfold f64OfNat f64OfInt
  have hnz : (n : Int) ≠ 0 := by omega
  have hneg : ¬((n : Int) < 0) := by omega
  simp only [beq_iff_eq, hnz, ↓reduceIte, decide_eq_false hneg]
  unfold roundRatio
  have hna : (n : Int).natAbs = n := Int.natAbs_natCast n
  have hn0 : n ≠ 0 := by omega
  simp only [beq_iff_eq, hna, hn0, ↓reduceIte, Nat.one_ne_zero]
  have h1 : natLog2 1 = 0 := by decide
  have hlog_lt : natLog2 n < 32 := natLog2_lt_of_lt_pow (by decide) hhi
  have he0_val : max (-1074) (0 + ((natLog2 n : Int) - (natLog2 1 : Int)) - 52) = (natLog2 n : Int) - 52 := by
    rw [h1]; omega
  rw [he0_val]
  have hs0 : (0 : Int) - ((natLog2 n : Int) - 52) ≥ 0 := by omega
  simp only [hs0, ↓reduceIte]
  have hn_ge : 2 ^ natLog2 n ≤ n := pow_natLog2_le n hlo
  have hn_lt : n < 2 ^ (natLog2 n + 1) := lt_pow_succ_natLog2 n
  have hnumLo : two52 * 1 ≤ (n <<< (0 - ((natLog2 n : Int) - 52)).toNat) * 2 := by
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ natLog2 n * 2 ^ (52 - natLog2 n) = two52 := by
      rw [← Nat.pow_add, show natLog2 n + (52 - natLog2 n) = 52 by omega]; decide
    have hmul : 2 ^ natLog2 n * 2 ^ (52 - natLog2 n) ≤ n * 2 ^ (0 - ((natLog2 n : Int) - 52)).toNat := by
      rw [show (0 - ((natLog2 n : Int) - 52)).toNat = 52 - natLog2 n by omega]
      exact Nat.mul_le_mul_right _ hn_ge
    omega
  have hnumHi : (n <<< (0 - ((natLog2 n : Int) - 52)).toNat) < two53 * 1 := by
    rw [Nat.shiftLeft_eq]
    have h1' : n * 2 ^ (52 - natLog2 n) < 2 ^ (natLog2 n + 1) * 2 ^ (52 - natLog2 n) :=
      Nat.mul_lt_mul_of_pos_right hn_lt (Nat.pow_pos (by decide))
    have hpow : 2 ^ (natLog2 n + 1) * 2 ^ (52 - natLog2 n) = two53 := by
      rw [← Nat.pow_add, show natLog2 n + 1 + (52 - natLog2 n) = 53 by omega]; decide
    rw [show (0 - ((natLog2 n : Int) - 52)).toNat = 52 - natLog2 n by omega]
    omega
  obtain ⟨sig, exp, heq, hs1, hs2, he1, he2⟩ :=
    roundStep_normal false ((natLog2 n : Int) - 52) _ 1 (by decide) hnumLo hnumHi (by omega) (by omega)
  exact ⟨sig, exp, heq, hs1, hs2, by omega, by omega⟩

theorem f64Mul_expLe (a b : F64) (ba bb : Int)
    (ha : f64ExpLe ba a = true) (hb : f64ExpLe bb b = true)
    (hlo : -1073 ≤ ba + bb + 54) (hhi : ba + bb + 54 ≤ 971) :
    f64ExpLe (ba + bb + 54) (f64Mul a b) = true := by
  cases a with
  | zero na => cases b <;> simp [f64Mul, f64ExpLe] at hb ⊢
  | finite na sa ea =>
    cases b with
    | zero nb => simp [f64Mul, f64ExpLe]
    | finite nb sb eb =>
      have hsa : 0 < sa ∧ sa < two53 ∧ ea ≤ ba := by simpa [f64ExpLe] using ha
      have hsb : 0 < sb ∧ sb < two53 ∧ eb ≤ bb := by simpa [f64ExpLe] using hb
      simp only [f64Mul]
      apply roundRatio_expLe _ (sa * sb) 1 (ea + eb) (ba + bb + 54) (by decide) _ hlo hhi
      have hprod : sa * sb < 2 ^ 106 := by
        have h2 : two53 = 2 ^ 53 := by decide
        have := Nat.mul_lt_mul_of_lt_of_lt hsa.2.1 hsb.2.1
        rw [h2] at this; exact this
      have hlog : natLog2 (sa * sb) < 106 := natLog2_lt_of_lt_pow (by decide) hprod
      have h1 : natLog2 1 = 0 := by decide
      rw [h1]; omega
    | inf _ => simp [f64ExpLe] at hb
    | nan => simp [f64ExpLe] at hb
  | inf _ => simp [f64ExpLe] at ha
  | nan => simp [f64ExpLe] at ha

theorem f64Div_expLe (a b : F64) (ba ebMin : Int)
    (ha : f64ExpLe ba a = true)
    (hb : ∃ nb sb eb, b = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ ebMin ≤ eb)
    (hlo : -1073 ≤ ba - ebMin + 1) (hhi : ba - ebMin + 1 ≤ 971) :
    f64ExpLe (ba - ebMin + 1) (f64Div a b) = true := by
  rcases hb with ⟨nb, sb, eb, rfl, hsb_lo, hsb_hi, heb⟩
  cases a with
  | zero na => simp [f64Div, f64ExpLe]
  | finite na sa ea =>
    have hsa : 0 < sa ∧ sa < two53 ∧ ea ≤ ba := by simpa [f64ExpLe] using ha
    simp only [f64Div]
    have hsb_pos : 0 < sb := by simp only [two52] at hsb_lo; omega
    apply roundRatio_expLe _ sa sb (ea - eb) (ba - ebMin + 1) hsb_pos _ hlo hhi
    have hlog_a : natLog2 sa < 53 := natLog2_lt_of_lt_pow (by decide) (by simpa [two53] using hsa.2.1)
    have hlog_b : 52 ≤ natLog2 sb := by
      by_cases hlt : natLog2 sb < 52
      · exfalso
        have hsb_lt : sb < 2 ^ (natLog2 sb + 1) := lt_pow_succ_natLog2 sb
        have hp : 2 ^ (natLog2 sb + 1) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
        have : two52 = 2 ^ 52 := by decide
        omega
      · omega
    omega
  | inf _ => simp [f64ExpLe] at ha
  | nan => simp [f64ExpLe] at ha

theorem f64Add_expLe (a b : F64) (ba bb : Int)
    (ha : f64ExpLe ba a = true) (hb : f64ExpLe bb b = true)
    (hlo : -1073 ≤ max ba bb + 2) (hhi : max ba bb + 2 ≤ 971) :
    f64ExpLe (max ba bb + 2) (f64Add a b) = true := by
  cases a with
  | zero na =>
    cases b with
    | zero nb => rfl
    | finite nb sb eb => simpa [f64Add] using f64ExpLe_mono (by omega) hb
    | inf _ => simp [f64ExpLe] at hb
    | nan => simp [f64ExpLe] at hb
  | finite na sa ea =>
    cases b with
    | zero nb => simpa [f64Add] using f64ExpLe_mono (by omega) ha
    | finite nb sb eb =>
      have hsa : 0 < sa ∧ sa < two53 ∧ ea ≤ ba := by simpa [f64ExpLe] using ha
      have hsb : 0 < sb ∧ sb < two53 ∧ eb ≤ bb := by simpa [f64ExpLe] using hb
      simp only [f64Add]
      have h1 : natLog2 1 = 0 := by decide
      by_cases hlt : ea < eb
      · simp only [hlt, ↓reduceIte]
        by_cases h60 : eb - ea > 60
        · simp only [h60, ↓reduceIte]
          have hva : sb <<< 56 < 2 ^ 109 := by
            rw [Nat.shiftLeft_eq]
            have : sb < 2 ^ 53 := by simpa [two53] using hsb.2.1
            have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 56)
            exact Nat.lt_of_lt_of_le this (by decide)
          have hhelper : ∀ (sgn : Bool) (val : Nat), val ≤ sb <<< 56 + 1 →
              f64ExpLe (max ba bb + 2) (roundRatio sgn val 1 (eb - 56)) = true := by
            intro sgn val hval
            have hlog : natLog2 val < 110 := natLog2_lt_of_lt_pow (by decide) (by omega)
            apply roundRatio_expLe _ val 1 (eb - 56) (max ba bb + 2) (by decide) _ hlo hhi
            rw [h1]; omega
          split
          · exact hhelper _ _ (Nat.le_refl _)
          · split
            · rfl
            · split
              · exact hhelper _ _ (by omega)
              · exact hhelper _ _ (by omega)
        · simp only [h60, ↓reduceIte]
          have hsh : (eb - ea).toNat ≤ 60 := by omega
          have hbound_sum : sb <<< (eb - ea).toNat + sa < 2 ^ (54 + (eb - ea).toNat) := by
            rw [Nat.shiftLeft_eq]
            have hsb53 : sb < 2 ^ 53 := by simpa [two53] using hsb.2.1
            have hsa53 : sa < 2 ^ 53 := by simpa [two53] using hsa.2.1
            have h1' : sb * 2 ^ (eb - ea).toNat < 2 ^ 53 * 2 ^ (eb - ea).toNat :=
              Nat.mul_lt_mul_of_pos_right hsb53 (Nat.pow_pos (by decide))
            have h2' : sa < 2 ^ 53 * 2 ^ (eb - ea).toNat := by
              have hp : 1 ≤ 2 ^ (eb - ea).toNat := Nat.pow_pos (by decide)
              have : 2 ^ 53 ≤ 2 ^ 53 * 2 ^ (eb - ea).toNat := Nat.le_mul_of_pos_right _ hp
              omega
            have hpow : 2 ^ (54 + (eb - ea).toNat) = 2 ^ 53 * 2 ^ (eb - ea).toNat + 2 ^ 53 * 2 ^ (eb - ea).toNat := by
              rw [show 54 + (eb - ea).toNat = 1 + (53 + (eb - ea).toNat) by omega, Nat.pow_add, Nat.pow_add]
              omega
            omega
          have hhelper : ∀ (sgn : Bool) (val : Nat), val ≤ sb <<< (eb - ea).toNat + sa →
              f64ExpLe (max ba bb + 2) (roundRatio sgn val 1 ea) = true := by
            intro sgn val hval
            have hlog : natLog2 val < 54 + (eb - ea).toNat := natLog2_lt_of_lt_pow (by omega) (by omega)
            apply roundRatio_expLe _ val 1 ea (max ba bb + 2) (by decide) _ hlo hhi
            rw [h1]; omega
          split
          · exact hhelper _ _ (Nat.le_refl _)
          · split
            · rfl
            · split
              · exact hhelper _ _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
              · exact hhelper _ _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _))
      · simp only [hlt, ↓reduceIte]
        by_cases h60 : ea - eb > 60
        · simp only [h60, ↓reduceIte]
          have hva : sa <<< 56 < 2 ^ 109 := by
            rw [Nat.shiftLeft_eq]
            have : sa < 2 ^ 53 := by simpa [two53] using hsa.2.1
            have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2 ^ 56)
            exact Nat.lt_of_lt_of_le this (by decide)
          have hhelper : ∀ (sgn : Bool) (val : Nat), val ≤ sa <<< 56 + 1 →
              f64ExpLe (max ba bb + 2) (roundRatio sgn val 1 (ea - 56)) = true := by
            intro sgn val hval
            have hlog : natLog2 val < 110 := natLog2_lt_of_lt_pow (by decide) (by omega)
            apply roundRatio_expLe _ val 1 (ea - 56) (max ba bb + 2) (by decide) _ hlo hhi
            rw [h1]; omega
          split
          · exact hhelper _ _ (Nat.le_refl _)
          · split
            · rfl
            · split
              · exact hhelper _ _ (by omega)
              · exact hhelper _ _ (by omega)
        · simp only [h60, ↓reduceIte]
          have hsh : (ea - eb).toNat ≤ 60 := by omega
          have hbound_sum : sa <<< (ea - eb).toNat + sb < 2 ^ (54 + (ea - eb).toNat) := by
            rw [Nat.shiftLeft_eq]
            have hsa53 : sa < 2 ^ 53 := by simpa [two53] using hsa.2.1
            have hsb53 : sb < 2 ^ 53 := by simpa [two53] using hsb.2.1
            have h1' : sa * 2 ^ (ea - eb).toNat < 2 ^ 53 * 2 ^ (ea - eb).toNat :=
              Nat.mul_lt_mul_of_pos_right hsa53 (Nat.pow_pos (by decide))
            have h2' : sb < 2 ^ 53 * 2 ^ (ea - eb).toNat := by
              have hp : 1 ≤ 2 ^ (ea - eb).toNat := Nat.pow_pos (by decide)
              have : 2 ^ 53 ≤ 2 ^ 53 * 2 ^ (ea - eb).toNat := Nat.le_mul_of_pos_right _ hp
              omega
            have hpow : 2 ^ (54 + (ea - eb).toNat) = 2 ^ 53 * 2 ^ (ea - eb).toNat + 2 ^ 53 * 2 ^ (ea - eb).toNat := by
              rw [show 54 + (ea - eb).toNat = 1 + (53 + (ea - eb).toNat) by omega, Nat.pow_add, Nat.pow_add]
              omega
            omega
          have hhelper : ∀ (sgn : Bool) (val : Nat), val ≤ sa <<< (ea - eb).toNat + sb →
              f64ExpLe (max ba bb + 2) (roundRatio sgn val 1 eb) = true := by
            intro sgn val hval
            have hlog : natLog2 val < 54 + (ea - eb).toNat := natLog2_lt_of_lt_pow (by omega) (by omega)
            apply roundRatio_expLe _ val 1 eb (max ba bb + 2) (by decide) _ hlo hhi
            rw [h1]; omega
          split
          · exact hhelper _ _ (Nat.le_refl _)
          · split
            · rfl
            · split
              · exact hhelper _ _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
              · exact hhelper _ _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _))
    | inf _ => simp [f64ExpLe] at hb
    | nan => simp [f64ExpLe] at hb
  | inf _ => simp [f64ExpLe] at ha
  | nan => simp [f64ExpLe] at ha

theorem f64Sub_expLe (a b : F64) (ba bb : Int)
    (ha : f64ExpLe ba a = true) (hb : f64ExpLe bb b = true)
    (hlo : -1073 ≤ max ba bb + 2) (hhi : max ba bb + 2 ≤ 971) :
    f64ExpLe (max ba bb + 2) (f64Sub a b) = true := by
  apply f64Add_expLe a (f64Neg b) ba bb ha _ hlo hhi
  cases b <;> simp [f64Neg, f64ExpLe] at hb ⊢ <;> exact hb

theorem f64Mul_nonneg_finite (a b : F64)
    (ha_nn : f64IsNonNeg a = true) (hb_nn : f64IsNonNeg b = true)
    (ha_fin : f64IsFinite a = true) (hb_fin : f64IsFinite b = true) :
    f64IsNonNeg (f64Mul a b) = true := by
  cases a with
  | zero na =>
    cases b with
    | zero nb => rfl
    | finite nb sb eb => rfl
    | inf _ => simp [f64IsFinite] at hb_fin
    | nan => simp [f64IsFinite] at hb_fin
  | finite na sa ea =>
    have hna : na = false := by simp [f64IsNonNeg] at ha_nn; exact ha_nn
    cases b with
    | zero nb => rfl
    | finite nb sb eb =>
      have hnb : nb = false := by simp [f64IsNonNeg] at hb_nn; exact hb_nn
      subst hna; subst hnb
      simp only [f64Mul, bne_self_eq_false]
      exact roundRatio_nonneg _ _ _
    | inf _ => simp [f64IsFinite] at hb_fin
    | nan => simp [f64IsFinite] at hb_fin
  | inf _ => simp [f64IsFinite] at ha_fin
  | nan => simp [f64IsFinite] at ha_fin

theorem f64Add_nonneg_finite (a b : F64)
    (ha_nn : f64IsNonNeg a = true) (hb_nn : f64IsNonNeg b = true)
    (ha_fin : f64IsFinite a = true) (hb_fin : f64IsFinite b = true) :
    f64IsNonNeg (f64Add a b) = true := by
  cases a with
  | zero na =>
    cases b with
    | zero nb => rfl
    | finite nb sb eb => simpa [f64Add] using hb_nn
    | inf _ => simp [f64IsFinite] at hb_fin
    | nan => simp [f64IsFinite] at hb_fin
  | finite na sa ea =>
    have hna : na = false := by simp [f64IsNonNeg] at ha_nn; exact ha_nn
    cases b with
    | zero nb => simpa [f64Add] using ha_nn
    | finite nb sb eb =>
      have hnb : nb = false := by simp [f64IsNonNeg] at hb_nn; exact hb_nn
      subst hna; subst hnb
      by_cases hlt : ea < eb
      · simp only [f64Add, hlt, ↓reduceIte, beq_self_eq_true]
        split <;> exact roundRatio_nonneg _ _ _
      · simp only [f64Add, hlt, ↓reduceIte, beq_self_eq_true]
        split <;> exact roundRatio_nonneg _ _ _
    | inf _ => simp [f64IsFinite] at hb_fin
    | nan => simp [f64IsFinite] at hb_fin
  | inf _ => simp [f64IsFinite] at ha_fin
  | nan => simp [f64IsFinite] at ha_fin

def f64Canonical : F64 → Bool
  | .zero _ => true
  | .finite _ sig exp =>
    (two52 ≤ sig && sig < two53 && -1074 ≤ exp && exp ≤ 971) ||
    (0 < sig && sig < two52 && exp == -1074)
  | .inf _ => true
  | .nan => true

def f64Scaled1074 (x : F64) : Int :=
  match x with
  | .zero _ => 0
  | .finite neg sig exp =>
    let s : Int := if neg then -(sig : Int) else (sig : Int)
    s * (2 : Int) ^ (exp + 1074).toNat
  | .inf _ => 0
  | .nan => 0

def f64IsEvenSig : F64 → Bool
  | .zero _ => true
  | .finite _ sig _ => sig % 2 == 0
  | _ => false

def scale2Num (n : Nat) (e : Int) : Nat :=
  if e ≥ 0 then n * 2 ^ e.toNat else n

def scale2Den (d : Nat) (e : Int) : Nat :=
  if e ≥ 0 then d else d * 2 ^ (-e).toNat

theorem scale2Den_pos {d : Nat} (hd : 0 < d) (e : Int) : 0 < scale2Den d e := by
  unfold scale2Den
  split
  · exact hd
  · exact Nat.mul_pos hd (Nat.pow_pos (by decide))

private theorem two52_pow_eq : two52 = 2 ^ 52 := by decide
private theorem two53_pow_eq : two53 = 2 ^ 53 := by decide

theorem roundFinalize_canonical (neg : Bool) (q3 : Nat) (e3 : Int)
    (hlo : -1074 ≤ e3) (hsub : e3 > -1074 → q3 ≥ two52 ∨ q3 = 0) :
    f64Canonical (roundFinalize neg q3 e3) = true := by
  unfold roundFinalize
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · next hlt1 hne hlt2 =>
        have hpos : 0 < q3 := by
          have : q3 ≠ 0 := by intro h; apply hne; simp [h]
          omega
        have hlt_q : q3 < two53 := by omega
        have hle_e : e3 ≤ 971 := by omega
        by_cases hsub_e : e3 = -1074
        · by_cases hbig : two52 ≤ q3
          · simp [f64Canonical, hbig, hlt_q, hlo, hle_e]
          · simp [f64Canonical, hpos, show q3 < two52 by omega, hsub_e]
        · have hge_q : two52 ≤ q3 := by
            rcases hsub (by omega) with h | h
            · exact h
            · omega
          simp [f64Canonical, hge_q, hlt_q, hlo, hle_e]

theorem roundFinish_canonical (neg : Bool) (e1 : Int) (q1 r1 den0 : Nat)
    (hq : q1 < two53) (hlo : -1074 ≤ e1) (hsub : e1 > -1074 → two52 ≤ q1) :
    f64Canonical (roundFinish neg e1 q1 r1 den0) = true := by
  unfold roundFinish
  dsimp only
  by_cases hup : r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  · simp only [hup, ↓reduceIte]
    by_cases heq : q1 + 1 = two53
    · have heq' : (q1 + 1 == two53) = true := by simp [heq]
      simp only [heq', ↓reduceIte]
      apply roundFinalize_canonical _ _ _ (by omega)
      intro _; left; exact Nat.le_refl _
    · have heq' : (q1 + 1 == two53) = false := by simp [heq]
      simp only [heq', Bool.false_eq_true, ↓reduceIte]
      apply roundFinalize_canonical _ _ _ hlo
      intro he; left; exact Nat.le_trans (hsub he) (Nat.le_succ _)
  · simp only [hup, ↓reduceIte]
    have heq' : (q1 == two53) = false := by simp; omega
    simp only [heq', Bool.false_eq_true, ↓reduceIte]
    apply roundFinalize_canonical _ _ _ hlo
    intro he; left; exact hsub he

theorem roundStep_canonical (neg : Bool) (e0 : Int) (num0 den0 : Nat)
    (hden : 0 < den0) (hnum : num0 < two53 * den0) (hlo : -1074 ≤ e0)
    (hsub : e0 > -1074 → two52 * den0 ≤ 2 * num0) :
    f64Canonical (roundStep neg e0 num0 den0) = true := by
  unfold roundStep
  dsimp only
  have hq0_lt : num0 / den0 < two53 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnum)
  by_cases hsh : num0 / den0 < two52 ∧ e0 > -1074
  · simp only [hsh, and_self, ↓reduceIte]
    have hnum_lt' : num0 < two52 * den0 := by
      have hdm := Nat.div_add_mod num0 den0
      have hmod := Nat.mod_lt num0 hden
      have : den0 * (num0 / den0) ≤ den0 * (two52 - 1) := Nat.mul_le_mul_left den0 (by omega)
      simp only [two52] at *
      omega
    have h2num : num0 <<< 1 = 2 * num0 := by rw [Nat.shiftLeft_eq]; omega
    have hq1_lt : (num0 <<< 1) / den0 < two53 := by
      rw [h2num]
      apply Nat.div_lt_of_lt_mul
      simp only [two52, two53] at *
      omega
    have hq1_ge : two52 ≤ (num0 <<< 1) / den0 := by
      rw [h2num]
      exact (Nat.le_div_iff_mul_le hden).mpr (hsub hsh.2)
    exact roundFinish_canonical neg (e0 - 1) _ _ den0 hq1_lt (by omega) (fun _ => hq1_ge)
  · simp only [hsh, ↓reduceIte]
    apply roundFinish_canonical neg e0 (num0 / den0) (num0 % den0) den0 hq0_lt hlo
    intro he
    by_cases hlt : num0 / den0 < two52
    · exfalso; exact hsh ⟨hlt, he⟩
    · omega

theorem roundRatio_canonical (neg : Bool) (num den : Nat) (exp : Int) :
    f64Canonical (roundRatio neg num den exp) = true := by
  unfold roundRatio
  split
  · rfl
  · split
    · rfl
    · next hnum0 hden0 =>
      dsimp only
      have hnum_pos : 0 < num := by
        have : num ≠ 0 := by intro h; apply hnum0; simp [h]
        omega
      have hden_pos : 0 < den := by
        have : den ≠ 0 := by intro h; apply hden0; simp [h]
        omega
      have hnum_lt : num < 2 ^ (natLog2 num + 1) := lt_pow_succ_natLog2 num
      have hnum_ge : 2 ^ natLog2 num ≤ num := pow_natLog2_le num hnum_pos
      have hden_lt : den < 2 ^ (natLog2 den + 1) := lt_pow_succ_natLog2 den
      have hden_ge : 2 ^ natLog2 den ≤ den := pow_natLog2_le den hden_pos
      let diff : Int := (natLog2 num : Int) - (natLog2 den : Int)
      let e0 : Int := max (-1074) (exp + diff - 52)
      let s0 : Int := exp - e0
      have hden_pos0 : 0 < (if s0 ≥ 0 then den else den <<< (-s0).toNat) := by
        split
        · exact hden_pos
        · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hden_pos (Nat.pow_pos (by decide))
      have hnum_lt0 : (if s0 ≥ 0 then num <<< s0.toNat else num) <
          two53 * (if s0 ≥ 0 then den else den <<< (-s0).toNat) := by
        split
        · next hs =>
          have hs_nat : s0.toNat + natLog2 num + 1 ≤ 53 + natLog2 den := by
            have : s0 ≤ 52 - diff := by omega
            omega
          rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat ≤ 2 ^ (53 + natLog2 den) := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have h1 : num * 2 ^ s0.toNat < 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat :=
            Nat.mul_lt_mul_of_pos_right hnum_lt (Nat.pow_pos (by decide))
          have h2 : two53 * den ≥ 2 ^ 53 * 2 ^ natLog2 den := by
            rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_ge
          have hpow2 : 2 ^ (53 + natLog2 den) = 2 ^ 53 * 2 ^ natLog2 den := Nat.pow_add 2 53 (natLog2 den)
          omega
        · next hs =>
          have hs_neg : (-s0).toNat + natLog2 den + 53 ≥ natLog2 num + 1 := by
            have : s0 ≤ 52 - diff := by omega
            omega
          rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ (natLog2 num + 1) ≤ 2 ^ (53 + (natLog2 den + (-s0).toNat)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow2 : 2 ^ (53 + (natLog2 den + (-s0).toNat)) =
              2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
            rw [Nat.pow_add, Nat.pow_add]
          have hden_mul : 2 ^ natLog2 den * 2 ^ (-s0).toNat ≤ den * 2 ^ (-s0).toNat :=
            Nat.mul_le_mul_right _ hden_ge
          have hmul_two : two53 * (den * 2 ^ (-s0).toNat) ≥ 2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
            rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_mul
          exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnum_lt hpow) (by rw [hpow2]; exact hmul_two)
      have hsub : e0 > -1074 → two52 * (if s0 ≥ 0 then den else den <<< (-s0).toNat) ≤
          2 * (if s0 ≥ 0 then num <<< s0.toNat else num) := by
        intro he0_gt
        have hs0_eq : s0 = 52 - diff := by omega
        split
        · next hs =>
          have hnat : s0.toNat + natLog2 num = 52 + natLog2 den := by omega
          rw [Nat.shiftLeft_eq]
          have hden2 : two52 * den < 2 ^ 52 * 2 ^ (natLog2 den + 1) := by
            rw [two52_pow_eq]; exact Nat.mul_lt_mul_of_pos_left hden_lt (Nat.pow_pos (by decide))
          have hpow : 2 ^ 52 * 2 ^ (natLog2 den + 1) = 2 * (2 ^ natLog2 num * 2 ^ s0.toNat) := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
            congr 1; omega
          have hnum2 : 2 ^ natLog2 num * 2 ^ s0.toNat ≤ num * 2 ^ s0.toNat :=
            Nat.mul_le_mul_right _ hnum_ge
          omega
        · next hs =>
          have hnat : (-s0).toNat + natLog2 den + 52 = natLog2 num := by omega
          rw [Nat.shiftLeft_eq]
          have hden2 : two52 * (den * 2 ^ (-s0).toNat) < 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) := by
            rw [two52_pow_eq]
            exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hden_lt (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
          have hpow : 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) = 2 * 2 ^ natLog2 num := by
            rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
            congr 1; omega
          omega
      exact roundStep_canonical neg e0 _ _ hden_pos0 hnum_lt0 (Int.le_max_left _ _) hsub

theorem f64OfInt_canonical (i : Int) : f64Canonical (f64OfInt i) = true := by
  unfold f64OfInt
  split
  · rfl
  · exact roundRatio_canonical _ _ _ _

theorem f64OfNat_canonical (n : Nat) : f64Canonical (f64OfNat n) = true :=
  f64OfInt_canonical (n : Int)

theorem f64Neg_canonical (x : F64) (hx : f64Canonical x = true) : f64Canonical (f64Neg x) = true := by
  cases x with
  | zero _ => rfl
  | finite _ sig exp => simpa [f64Neg, f64Canonical] using hx
  | inf _ => rfl
  | nan => rfl

theorem f64Mul_canonical (a b : F64) : f64Canonical (f64Mul a b) = true := by
  cases a <;> cases b <;> try rfl
  exact roundRatio_canonical _ _ _ _

theorem f64Div_canonical (a b : F64) : f64Canonical (f64Div a b) = true := by
  cases a <;> cases b <;> try rfl
  exact roundRatio_canonical _ _ _ _

private theorem f64Add_finite_branch (na' nb' : Bool) (va vb : Nat) (baseE : Int) :
    f64Canonical (if na' == nb' then roundRatio na' (va + vb) 1 baseE
      else if va == vb then f64Zero
      else if va > vb then roundRatio na' (va - vb) 1 baseE
      else roundRatio nb' (vb - va) 1 baseE) = true := by
  split
  · exact roundRatio_canonical _ _ _ _
  · split
    · rfl
    · split <;> exact roundRatio_canonical _ _ _ _

theorem f64Add_canonical (a b : F64) (ha : f64Canonical a = true) (hb : f64Canonical b = true) :
    f64Canonical (f64Add a b) = true := by
  cases a with
  | zero na =>
    cases b with
    | zero nb => rfl
    | finite _ _ _ => simpa [f64Add] using hb
    | inf _ => rfl
    | nan => rfl
  | finite na sa ea =>
    cases b with
    | zero nb => simpa [f64Add] using ha
    | finite nb sb eb =>
      unfold f64Add
      dsimp only
      exact f64Add_finite_branch _ _ _ _ _
    | inf _ => rfl
    | nan => rfl
  | inf na =>
    cases b with
    | zero _ => rfl
    | finite _ _ _ => rfl
    | inf nb => simp only [f64Add]; split <;> rfl
    | nan => rfl
  | nan => rfl

theorem f64Sub_canonical (a b : F64) (ha : f64Canonical a = true) (hb : f64Canonical b = true) :
    f64Canonical (f64Sub a b) = true :=
  f64Add_canonical a (f64Neg b) ha (f64Neg_canonical b hb)

theorem f64Min_canonical (a b : F64) (ha : f64Canonical a = true) (hb : f64Canonical b = true) :
    f64Canonical (f64Min a b) = true := by
  cases a <;> cases b <;> first | exact ha | exact hb | (simp only [f64Min]; split <;> first | exact ha | exact hb)

theorem f64Max_canonical (a b : F64) (ha : f64Canonical a = true) (hb : f64Canonical b = true) :
    f64Canonical (f64Max a b) = true := by
  cases a <;> cases b <;> first | exact ha | exact hb | (simp only [f64Max]; split <;> first | exact ha | exact hb)

theorem f64Clamp_canonical (x lo hi : F64)
    (hx : f64Canonical x = true) (hlo : f64Canonical lo = true) (hhi : f64Canonical hi = true) :
    f64Canonical (f64Clamp x lo hi) = true :=
  f64Max_canonical lo (f64Min x hi) hlo (f64Min_canonical x hi hx hhi)

theorem f64ToBits_subnormal_exp {neg : Bool} {sig : Nat} {exp : Int}
    (hc : f64Canonical (.finite neg sig exp) = true) (hlt : sig < two52) :
    exp = -1074 := by
  simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨hge, _⟩, _⟩, _⟩ | ⟨⟨_, _⟩, heq⟩
  · omega
  · exact heq

private theorem f64Mag_canonical_cases (sa sb : Nat) (ea eb : Int)
    (ha : f64Canonical (.finite false sa ea) = true)
    (hb : f64Canonical (.finite false sb eb) = true) :
    (f64MagLt sa ea sb eb = true ↔ sa * 2 ^ (ea + 1074).toNat < sb * 2 ^ (eb + 1074).toNat) ∧
    (f64MagEq sa ea sb eb = true ↔ sa * 2 ^ (ea + 1074).toNat = sb * 2 ^ (eb + 1074).toNat) := by
  simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha hb
  have h252_pos : 0 < two52 := by decide
  have h252_lt : two52 < two53 := by decide
  have hsa_pos : 0 < sa := by omega
  have hsb_pos : 0 < sb := by omega
  have hsa_hi : sa < two53 := by omega
  have hsb_hi : sb < two53 := by omega
  have hea_ge : -1074 ≤ ea := by omega
  have heb_ge : -1074 ≤ eb := by omega
  unfold f64MagLt f64MagEq
  dsimp only
  by_cases hge : ea ≥ eb
  · simp only [hge, ↓reduceIte]
    by_cases h60 : ea - eb > 60
    · simp only [h60, ↓reduceIte, decide_eq_true_eq]
      have hsa_ge : two52 ≤ sa := by
        rcases ha with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨_, _⟩, heq⟩
        · exact h
        · omega
      have hdiff : (ea + 1074).toNat = (ea - eb).toNat + (eb + 1074).toNat := by omega
      have hpow61 : 2 ^ 61 ≤ 2 ^ (ea - eb).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt_pow : sb < sa * 2 ^ (ea - eb).toNat := by
        have hsb53 : sb < 2 ^ 53 := by rw [← two53_pow_eq]; exact hsb_hi
        have hsa52 : 2 ^ 52 ≤ sa := by rw [← two52_pow_eq]; exact hsa_ge
        have h1 : sa * 2 ^ (ea - eb).toNat ≥ 2 ^ 52 * 2 ^ 61 := Nat.mul_le_mul hsa52 hpow61
        have h2 : (2 : Nat) ^ 53 < 2 ^ 52 * 2 ^ 61 := by decide
        omega
      have hpow_pos : 0 < 2 ^ (eb + 1074).toNat := Nat.pow_pos (by decide)
      have hlt_full : sb * 2 ^ (eb + 1074).toNat < sa * 2 ^ (ea + 1074).toNat := by
        rw [hdiff, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hlt_pow hpow_pos
      refine ⟨⟨fun h => by simp at h, fun h => by omega⟩, ⟨fun h => by simp at h, fun h => by omega⟩⟩
    · simp only [h60, ↓reduceIte, decide_eq_true_eq, beq_iff_eq]
      have hdiff : (ea + 1074).toNat = (ea - eb).toNat + (eb + 1074).toNat := by omega
      have hpow_pos : 0 < 2 ^ (eb + 1074).toNat := Nat.pow_pos (by decide)
      rw [Nat.shiftLeft_eq, hdiff, Nat.pow_add, ← Nat.mul_assoc]
      exact ⟨(Nat.mul_lt_mul_right hpow_pos).symm, (Nat.mul_right_cancel_iff hpow_pos).symm⟩
  · simp only [hge, ↓reduceIte]
    by_cases h60 : eb - ea > 60
    · simp only [h60, ↓reduceIte, decide_eq_true_eq]
      have hsb_ge : two52 ≤ sb := by
        rcases hb with ⟨⟨⟨h, _⟩, _⟩, _⟩ | ⟨⟨_, _⟩, heq⟩
        · exact h
        · omega
      have hdiff : (eb + 1074).toNat = (eb - ea).toNat + (ea + 1074).toNat := by omega
      have hpow61 : 2 ^ 61 ≤ 2 ^ (eb - ea).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt_pow : sa < sb * 2 ^ (eb - ea).toNat := by
        have hsa53 : sa < 2 ^ 53 := by rw [← two53_pow_eq]; exact hsa_hi
        have hsb52 : 2 ^ 52 ≤ sb := by rw [← two52_pow_eq]; exact hsb_ge
        have h1 : sb * 2 ^ (eb - ea).toNat ≥ 2 ^ 52 * 2 ^ 61 := Nat.mul_le_mul hsb52 hpow61
        have h2 : (2 : Nat) ^ 53 < 2 ^ 52 * 2 ^ 61 := by decide
        omega
      have hpow_pos : 0 < 2 ^ (ea + 1074).toNat := Nat.pow_pos (by decide)
      have hlt_full : sa * 2 ^ (ea + 1074).toNat < sb * 2 ^ (eb + 1074).toNat := by
        rw [hdiff, Nat.pow_add, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right hlt_pow hpow_pos
      refine ⟨⟨fun _ => hlt_full, fun _ => by decide⟩, ⟨fun h => by simp at h, fun h => by omega⟩⟩
    · simp only [h60, ↓reduceIte, decide_eq_true_eq, beq_iff_eq]
      have hdiff : (eb + 1074).toNat = (eb - ea).toNat + (ea + 1074).toNat := by omega
      have hpow_pos : 0 < 2 ^ (ea + 1074).toNat := Nat.pow_pos (by decide)
      rw [Nat.shiftLeft_eq, hdiff, Nat.pow_add, ← Nat.mul_assoc]
      exact ⟨(Nat.mul_lt_mul_right hpow_pos).symm, (Nat.mul_right_cancel_iff hpow_pos).symm⟩

private theorem f64Scaled1074_pos_of_nonneg_finite {sig : Nat} {exp : Int}
    (hc : f64Canonical (.finite false sig exp) = true) :
    0 < f64Scaled1074 (.finite false sig exp) := by
  simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have h252_pos : 0 < two52 := by decide
  have hsig : 0 < sig := by omega
  simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
  have hpow : (0 : Int) < (2 : Int) ^ (exp + 1074).toNat := by
    have : ((2 ^ (exp + 1074).toNat : Nat) : Int) = (2 : Int) ^ (exp + 1074).toNat := by
      rw [Int.natCast_pow]; rfl
    rw [← this]
    exact Int.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))
  exact Int.mul_pos (Int.natCast_pos.mpr hsig) hpow

theorem f64Le_iff_scaled1074 (a b : F64)
    (ha : f64Canonical a = true) (hb : f64Canonical b = true)
    (haf : f64IsFinite a = true) (hbf : f64IsFinite b = true) :
    f64Le a b = true ↔ f64Scaled1074 a ≤ f64Scaled1074 b := by
  cases a with
  | zero na =>
    cases b with
    | zero nb => simp [f64Le, f64Scaled1074]
    | finite nb sb eb =>
      simp only [f64Le, f64Lt, f64Scaled1074]
      cases nb
      · have hpos := f64Scaled1074_pos_of_nonneg_finite hb
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hpos
        have h0le : (0 : Int) ≤ (sb : Int) * (2 : Int) ^ (eb + 1074).toNat := Int.le_of_lt hpos
        simp [h0le]
      · have hpos := f64Scaled1074_pos_of_nonneg_finite (by simpa [f64Canonical] using hb)
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hpos
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [Int.neg_mul]
        simp
        exact hpos
    | inf _ => simp [f64IsFinite] at hbf
    | nan => simp [f64IsFinite] at hbf
  | finite na sa ea =>
    cases b with
    | zero nb =>
      simp only [f64Le, f64Lt, f64Scaled1074]
      cases na
      · have hpos := f64Scaled1074_pos_of_nonneg_finite ha
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hpos
        simp only [Bool.false_eq_true]
        have hbad : ¬((sa : Int) * (2 : Int) ^ (ea + 1074).toNat ≤ 0) := by omega
        simp [hbad]
      · have hpos := f64Scaled1074_pos_of_nonneg_finite (by simpa [f64Canonical] using ha)
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hpos
        simp only [↓reduceIte]
        rw [Int.neg_mul]
        have hok : -((sa : Int) * (2 : Int) ^ (ea + 1074).toNat) ≤ 0 := by omega
        simp [hok]
    | finite nb sb eb =>
      have ha' : f64Canonical (.finite false sa ea) = true := by simpa [f64Canonical] using ha
      have hb' : f64Canonical (.finite false sb eb) = true := by simpa [f64Canonical] using hb
      have hmag := f64Mag_canonical_cases sa sb ea eb ha' hb'
      have hposa := f64Scaled1074_pos_of_nonneg_finite ha'
      have hposb := f64Scaled1074_pos_of_nonneg_finite hb'
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hposa hposb
      have heq_iff : (f64MagEq sa ea sb eb = true) ↔
          ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat = (sb : Int) * (2 : Int) ^ (eb + 1074).toNat) := by
        rw [hmag.2]
        have hc : ∀ (x k : Nat), ((x * 2 ^ k : Nat) : Int) = (x : Int) * (2 : Int) ^ k := fun x k => by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [← Int.ofNat_inj, hc, hc]
      cases na <;> cases nb
      · simp only [f64Le, f64Lt, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, beq_self_eq_true, true_and]
        have hlt_iff : (f64MagLt sa ea sb eb = true) ↔
            ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat < (sb : Int) * (2 : Int) ^ (eb + 1074).toNat) := by
          rw [hmag.1]
          have hc : ∀ (x k : Nat), ((x * 2 ^ k : Nat) : Int) = (x : Int) * (2 : Int) ^ k := fun x k => by
            rw [Int.natCast_mul, Int.natCast_pow]; rfl
          rw [← Int.ofNat_lt, hc, hc]
        by_cases heq : f64MagEq sa ea sb eb = true
        · simp [heq, heq_iff.mp heq]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          rw [hlt_iff]
          have hne : (sa : Int) * (2 : Int) ^ (ea + 1074).toNat ≠ (sb : Int) * (2 : Int) ^ (eb + 1074).toNat :=
            fun h => heq (heq_iff.mpr h)
          omega
      · simp only [f64Le, f64Lt, f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
        simp only [beq_iff_eq, Bool.false_eq_true, false_and, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
        rw [Int.neg_mul]
        have hbad : ¬((sa : Int) * (2 : Int) ^ (ea + 1074).toNat ≤ -((sb : Int) * (2 : Int) ^ (eb + 1074).toNat)) := by omega
        simp [hbad]
      · simp only [f64Le, f64Lt, f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
        simp only [beq_iff_eq, Bool.true_eq_false, false_and, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
        rw [Int.neg_mul]
        have hok : -((sa : Int) * (2 : Int) ^ (ea + 1074).toNat) ≤ (sb : Int) * (2 : Int) ^ (eb + 1074).toNat := by omega
        simp [hok]
      · simp only [f64Le, f64Lt, f64Scaled1074, ↓reduceIte, beq_self_eq_true, true_and, bne_self_eq_false]
        rw [Int.neg_mul, Int.neg_mul]
        have hlt_iff : (f64MagLt sb eb sa ea = true) ↔
            ((sb : Int) * (2 : Int) ^ (eb + 1074).toNat < (sa : Int) * (2 : Int) ^ (ea + 1074).toNat) := by
          rw [(f64Mag_canonical_cases sb sa eb ea hb' ha').1]
          have hc : ∀ (x k : Nat), ((x * 2 ^ k : Nat) : Int) = (x : Int) * (2 : Int) ^ k := fun x k => by
            rw [Int.natCast_mul, Int.natCast_pow]; rfl
          rw [← Int.ofNat_lt, hc, hc]
        by_cases heq : f64MagEq sa ea sb eb = true
        · simp [heq, heq_iff.mp heq]
        · simp only [heq, Bool.false_eq_true, ↓reduceIte]
          rw [hlt_iff]
          have hne : (sa : Int) * (2 : Int) ^ (ea + 1074).toNat ≠ (sb : Int) * (2 : Int) ^ (eb + 1074).toNat :=
            fun h => heq (heq_iff.mpr h)
          omega
    | inf _ => simp [f64IsFinite] at hbf
    | nan => simp [f64IsFinite] at hbf
  | inf _ => simp [f64IsFinite] at haf
  | nan => simp [f64IsFinite] at haf

theorem f64Lt_iff_scaled1074 (a b : F64)
    (ha : f64Canonical a = true) (hb : f64Canonical b = true)
    (haf : f64IsFinite a = true) (hbf : f64IsFinite b = true) :
    f64Lt a b = true ↔ f64Scaled1074 a < f64Scaled1074 b := by
  have h2 := f64Le_iff_scaled1074 b a hb ha hbf haf
  have hlt_def : f64Lt a b = !(f64Le b a) := by
    cases a with
    | zero na =>
      cases b with
      | zero nb => simp [f64Lt, f64Le]
      | finite nb sb eb => cases nb <;> simp [f64Lt, f64Le]
      | inf _ => simp [f64IsFinite] at hbf
      | nan => simp [f64IsFinite] at hbf
    | finite na sa ea =>
      cases b with
      | zero nb => cases na <;> simp [f64Lt, f64Le]
      | finite nb sb eb =>
        have ha' : f64Canonical (.finite false sa ea) = true := by simpa [f64Canonical] using ha
        have hb' : f64Canonical (.finite false sb eb) = true := by simpa [f64Canonical] using hb
        have hm1 := f64Mag_canonical_cases sa sb ea eb ha' hb'
        have hm2 := f64Mag_canonical_cases sb sa eb ea hb' ha'
        cases na <;> cases nb <;> simp only [f64Lt, f64Le, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, bne_self_eq_false, bne_iff_ne, ne_eq, beq_self_eq_true, beq_iff_eq, true_and, false_and]
        · by_cases heq : f64MagEq sb eb sa ea = true
          · have : sa * 2 ^ (ea + 1074).toNat = sb * 2 ^ (eb + 1074).toNat := (hm2.2.mp heq).symm
            have hltf : ¬(f64MagLt sa ea sb eb = true) := by rw [hm1.1]; omega
            simp [heq, hltf]
          · have hne : sa * 2 ^ (ea + 1074).toNat ≠ sb * 2 ^ (eb + 1074).toNat := fun h => heq (hm2.2.mpr h.symm)
            simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt1 : f64MagLt sa ea sb eb = true
            · have hlt2 : ¬(f64MagLt sb eb sa ea = true) := by rw [hm1.1] at hlt1; rw [hm2.1]; omega
              simp [hlt1, hlt2]
            · have hlt2 : f64MagLt sb eb sa ea = true := by rw [hm1.1] at hlt1; rw [hm2.1]; omega
              simp [hlt1, hlt2]
        · simp
        · simp
        · by_cases heq : f64MagEq sb eb sa ea = true
          · have : sa * 2 ^ (ea + 1074).toNat = sb * 2 ^ (eb + 1074).toNat := (hm2.2.mp heq).symm
            have hltf : ¬(f64MagLt sb eb sa ea = true) := by rw [hm2.1]; omega
            simp [heq, hltf]
          · have hne : sa * 2 ^ (ea + 1074).toNat ≠ sb * 2 ^ (eb + 1074).toNat := fun h => heq (hm2.2.mpr h.symm)
            simp only [heq, Bool.false_eq_true, ↓reduceIte]
            by_cases hlt2 : f64MagLt sb eb sa ea = true
            · have hlt1 : ¬(f64MagLt sa ea sb eb = true) := by rw [hm2.1] at hlt2; rw [hm1.1]; omega
              simp [hlt1, hlt2]
            · have hlt1 : f64MagLt sa ea sb eb = true := by rw [hm2.1] at hlt2; rw [hm1.1]; omega
              simp [hlt1, hlt2]
      | inf _ => simp [f64IsFinite] at hbf
      | nan => simp [f64IsFinite] at hbf
    | inf _ => simp [f64IsFinite] at haf
    | nan => simp [f64IsFinite] at haf
  rw [hlt_def]
  constructor
  · intro h
    have hf : f64Le b a = false := by simpa using h
    by_cases hge : f64Scaled1074 b ≤ f64Scaled1074 a
    · exfalso
      have : f64Le b a = true := h2.mpr hge
      simp_all
    · omega
  · intro hlt
    have hf : ¬(f64Le b a = true) := by rw [h2]; omega
    simp [hf]

private theorem roundRatio_scaled_identity_aux (num den : Nat) (exp e0 : Int)
    (he0_ge : -1074 ≤ e0) :
    let s0 : Int := exp - e0
    let num0 := if s0 ≥ 0 then num <<< s0.toNat else num
    let den0 := if s0 ≥ 0 then den else den <<< (-s0).toNat
    num0 * 2 ^ (e0 + 1074).toNat * scale2Den den (exp + 1074) =
    scale2Num num (exp + 1074) * den0 := by
  by_cases hs : exp - e0 ≥ 0
  · simp only [hs, ↓reduceIte]
    have hexp_ge : 0 ≤ exp + 1074 := by omega
    simp only [scale2Num, scale2Den, hexp_ge, ↓reduceIte]
    have hsplit : (exp + 1074).toNat = (exp - e0).toNat + (e0 + 1074).toNat := by omega
    rw [Nat.shiftLeft_eq, hsplit, Nat.pow_add]
    rw [Nat.mul_assoc num (2 ^ (exp - e0).toNat) (2 ^ (e0 + 1074).toNat)]
  · simp only [hs, ↓reduceIte]
    by_cases hexp : exp + 1074 ≥ 0
    · simp only [scale2Num, scale2Den, hexp, ↓reduceIte]
      have hsplit : (e0 + 1074).toNat = (exp + 1074).toNat + (-(exp - e0)).toNat := by omega
      rw [Nat.shiftLeft_eq, hsplit, Nat.pow_add, ← Nat.mul_assoc num (2 ^ (exp + 1074).toNat) (2 ^ (-(exp - e0)).toNat)]
      rw [Nat.mul_assoc (num * 2 ^ (exp + 1074).toNat) (2 ^ (-(exp - e0)).toNat) den]
      rw [Nat.mul_comm (2 ^ (-(exp - e0)).toNat) den]
    · simp only [scale2Num, scale2Den, hexp, ↓reduceIte]
      have hsplit : (-(exp - e0)).toNat = (e0 + 1074).toNat + (-(exp + 1074)).toNat := by omega
      rw [Nat.shiftLeft_eq, hsplit, Nat.pow_add]
      rw [Nat.mul_assoc num (2 ^ (e0 + 1074).toNat) (den * 2 ^ (-(exp + 1074)).toNat)]
      rw [Nat.mul_left_comm (2 ^ (e0 + 1074).toNat) den (2 ^ (-(exp + 1074)).toNat)]

private theorem roundRatio_scaled_identity (num den : Nat) (exp : Int) :
    let diff : Int := (natLog2 num : Int) - (natLog2 den : Int)
    let e0 : Int := max (-1074) (exp + diff - 52)
    let s0 : Int := exp - e0
    let num0 := if s0 ≥ 0 then num <<< s0.toNat else num
    let den0 := if s0 ≥ 0 then den else den <<< (-s0).toNat
    num0 * 2 ^ (e0 + 1074).toNat * scale2Den den (exp + 1074) =
    scale2Num num (exp + 1074) * den0 :=
  roundRatio_scaled_identity_aux num den exp (max (-1074) (exp + ((natLog2 num : Int) - (natLog2 den : Int)) - 52)) (Int.le_max_left _ _)

private theorem roundFinish_nonneg_finite_eq (e1 : Int) (q1 r1 den0 : Nat)
    (hq : q1 < two53) (hlo : -1074 ≤ e1) (he : e1 + 1 ≤ 971) :
    f64IsFinite (roundFinish false e1 q1 r1 den0) = true ∧
    f64IsNonNeg (roundFinish false e1 q1 r1 den0) = true ∧
    let roundUp := r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
    let q2 := if roundUp then q1 + 1 else q1
    f64Scaled1074 (roundFinish false e1 q1 r1 den0) = (q2 : Int) * (2 : Int) ^ (e1 + 1074).toNat := by
  unfold roundFinish
  dsimp only
  by_cases hup : r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  · simp only [hup, ↓reduceIte]
    by_cases heq : q1 + 1 = two53
    · have heq' : (q1 + 1 == two53) = true := by simp [heq]
      simp only [heq', ↓reduceIte]
      have h1 : ¬(e1 + 1 > 971) := by omega
      have h2 : (two52 == 0) = false := by decide
      have h3 : ¬(two52 ≥ two53) := by decide
      simp only [roundFinalize, h1, h2, h3, ↓reduceIte, f64IsFinite, f64IsNonNeg, f64Scaled1074, Bool.false_eq_true]
      refine ⟨by simp, by simp, ?_⟩
      have hexp : (e1 + 1 + 1074).toNat = (e1 + 1074).toNat + 1 := by omega
      have h252_mul : (two52 : Int) * 2 = (two53 : Int) := by decide
      have hq1_i : ((q1 + 1 : Nat) : Int) = (two53 : Int) := by omega
      rw [hexp, Int.pow_add, Int.pow_one, ← Int.mul_assoc, Int.mul_right_comm (two52 : Int) _ 2, h252_mul, ← hq1_i]
    · have heq' : (q1 + 1 == two53) = false := by simp [heq]
      simp only [heq', Bool.false_eq_true, ↓reduceIte]
      have h1 : ¬(e1 > 971) := by omega
      have h2 : (q1 + 1 == 0) = false := by simp
      have h3 : ¬(q1 + 1 ≥ two53) := by omega
      simp [roundFinalize, h1, h2, h3, f64IsFinite, f64IsNonNeg, f64Scaled1074]
  · simp only [hup, ↓reduceIte]
    have heq' : (q1 == two53) = false := by simp; omega
    simp only [heq', Bool.false_eq_true, ↓reduceIte]
    have h1 : ¬(e1 > 971) := by omega
    have h3 : ¬(two53 ≤ q1) := by omega
    by_cases hq0 : q1 = 0
    · simp [roundFinalize, h1, hq0, f64IsFinite, f64IsNonNeg, f64Scaled1074]
    · have h2 : (q1 == 0) = false := by simp [hq0]
      simp [roundFinalize, h1, h2, h3, f64IsFinite, f64IsNonNeg, f64Scaled1074]

private theorem roundFinish_scaled1074_error (e1 : Int) (num1 den0 exN exD : Nat)
    (hden : 0 < den0) (he1_lo : -1074 ≤ e1) (he1_hi : e1 + 1 ≤ 971) (hnum1_lt : num1 < two53 * den0)
    (hnorm : e1 > -1074 → two52 * den0 ≤ num1) (hid1 : num1 * 2 ^ (e1 + 1074).toNat * exD = exN * den0) :
    f64IsFinite (roundFinish false e1 (num1 / den0) (num1 % den0) den0) = true ∧
    f64IsNonNeg (roundFinish false e1 (num1 / den0) (num1 % den0) den0) = true ∧
    f64Canonical (roundFinish false e1 (num1 / den0) (num1 % den0) den0) = true ∧
    2 * two53 * (f64Scaled1074 (roundFinish false e1 (num1 / den0) (num1 % den0) den0) * (exD : Int) - (exN : Int)).natAbs ≤
      2 * exN + two53 * exD := by
  have hq1_lt : num1 / den0 < two53 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnum1_lt)
  have hrf := roundFinish_nonneg_finite_eq e1 (num1 / den0) (num1 % den0) den0 hq1_lt he1_lo he1_hi
  have hcan := roundFinish_canonical false e1 (num1 / den0) (num1 % den0) den0 hq1_lt he1_lo
    (fun he => (Nat.le_div_iff_mul_le hden).mpr (hnorm he))
  refine ⟨hrf.1, hrf.2.1, hcan, ?_⟩
  rw [hrf.2.2]
  let q1 := num1 / den0
  let r1 := num1 % den0
  let roundUp := r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  let q2 := if roundUp then q1 + 1 else q1
  let P2 : Nat := 2 ^ (e1 + 1074).toNat
  have hP2_i : (2 : Int) ^ (e1 + 1074).toNat = (P2 : Int) := by dsimp only [P2]; rw [Int.natCast_pow]; rfl
  have hgoal_eq : (↑(if num1 % den0 * 2 > den0 ∨ (num1 % den0 * 2 == den0) = true ∧ (num1 / den0 % 2 == 1) = true
      then num1 / den0 + 1 else num1 / den0) : Int) * (2 : Int) ^ (e1 + 1074).toNat = (q2 : Int) * (P2 : Int) := by
    rw [hP2_i]
  rw [hgoal_eq]
  have hdm : q1 * den0 + r1 = num1 := by
    have := Nat.div_add_mod num1 den0
    rw [Nat.mul_comm] at this; exact this
  have hr1_lt : r1 < den0 := Nat.mod_lt num1 hden
  have hq_err : ((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * 2 ≤ den0 := by
    by_cases hu : roundUp
    · have h2r : r1 * 2 ≥ den0 := by
        rcases hu with hgt | ⟨heq, _⟩
        · omega
        · have : r1 * 2 = den0 := by simpa using heq
          omega
      have hq2 : q2 = q1 + 1 := by simp [q2, hu]
      rw [hq2]
      have hq1d : ((q1 + 1 : Nat) : Int) * (den0 : Int) = (q1 : Int) * (den0 : Int) + (den0 : Int) := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
      have hdiff : ((q1 + 1 : Nat) : Int) * (den0 : Int) - (num1 : Int) = ((den0 - r1 : Nat) : Int) := by
        have : ((den0 - r1 : Nat) : Int) = (den0 : Int) - (r1 : Int) := Int.ofNat_sub (by omega)
        omega
      rw [hdiff, Int.natAbs_natCast]
      omega
    · have h2r : r1 * 2 ≤ den0 := by
        by_cases hgt : r1 * 2 > den0
        · exfalso; exact hu (Or.inl hgt)
        · omega
      have hq2 : q2 = q1 := by simp [q2, hu]
      rw [hq2]
      have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
      have hdiff : (q1 : Int) * (den0 : Int) - (num1 : Int) = - (r1 : Int) := by omega
      rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
      omega
  have hid_i : (num1 : Int) * (P2 : Int) * (exD : Int) = (exN : Int) * (den0 : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, hid1]
  have hden_diff : (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)) =
      ((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int) := by
    calc (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int))
        = (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int)) - (den0 : Int) * (exN : Int) := Int.mul_sub _ _ _
      _ = (q2 : Int) * (den0 : Int) * (P2 : Int) * (exD : Int) - (exN : Int) * (den0 : Int) := by
          rw [← Int.mul_assoc (den0 : Int) ((q2 : Int) * (P2 : Int)) (exD : Int),
              ← Int.mul_assoc (den0 : Int) (q2 : Int) (P2 : Int),
              Int.mul_comm (den0 : Int) (q2 : Int),
              Int.mul_comm (den0 : Int) (exN : Int)]
      _ = (q2 : Int) * (den0 : Int) * (P2 : Int) * (exD : Int) - (num1 : Int) * (P2 : Int) * (exD : Int) := by rw [← hid_i]
      _ = ((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int) := by
          rw [← Int.sub_mul, ← Int.sub_mul]
  have hnat_eq : den0 * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs =
      ((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * P2 * exD := by
    have h1 : ((den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int))).natAbs =
        den0 * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : (((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int)).natAbs =
        ((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * P2 * exD := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [← h1, hden_diff, h2]
  have hstep1 : den0 * (((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs * 2) ≤
      den0 * (P2 * exD) := by
    calc den0 * (((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs * 2)
        = (den0 * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs) * 2 := (Nat.mul_assoc _ _ _).symm
      _ = (((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * P2 * exD) * 2 := by rw [hnat_eq]
      _ = (((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * 2) * (P2 * exD) := by
          rw [Nat.mul_assoc (((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs) P2 exD,
              Nat.mul_right_comm (((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs) (P2 * exD) 2]
      _ ≤ den0 * (P2 * exD) := Nat.mul_le_mul_right _ hq_err
  have hhalf : ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs * 2 ≤ P2 * exD :=
    Nat.le_of_mul_le_mul_left hstep1 hden
  have hmul253 : 2 * two53 * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs ≤
      two53 * (P2 * exD) := by
    calc 2 * two53 * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs
        = two53 * (((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs * 2) := by
            rw [Nat.mul_comm 2 two53, Nat.mul_assoc, Nat.mul_comm (((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs) 2]
      _ ≤ two53 * (P2 * exD) := Nat.mul_le_mul_left two53 hhalf
  by_cases he1074 : e1 = -1074
  · have hp2 : P2 = 1 := by simp [P2, he1074]
    rw [hp2] at hmul253 ⊢
    rw [Nat.one_mul] at hmul253
    exact Nat.le_trans hmul253 (Nat.le_add_left _ _)
  · have hnorm' : two52 * den0 ≤ num1 := hnorm (by omega)
    have hden_norm : den0 * (two52 * (P2 * exD)) ≤ den0 * exN := by
      calc den0 * (two52 * (P2 * exD))
          = two52 * den0 * P2 * exD := by
              rw [Nat.mul_comm den0 (two52 * (P2 * exD)), ← Nat.mul_assoc two52 P2 exD,
                  Nat.mul_right_comm (two52 * P2) exD den0, Nat.mul_right_comm two52 P2 den0]
        _ ≤ num1 * P2 * exD := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hnorm')
        _ = den0 * exN := by rw [hid1, Nat.mul_comm]
    have h252_le : two52 * (P2 * exD) ≤ exN := Nat.le_of_mul_le_mul_left hden_norm hden
    have h253_le : two53 * (P2 * exD) ≤ 2 * exN := by
      have : two53 = 2 * two52 := by decide
      rw [this, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 h252_le
    exact Nat.le_trans hmul253 (Nat.le_trans h253_le (Nat.le_add_right _ _))

private theorem roundStep_scaled1074_error (e0 : Int) (num0 den0 exN exD : Nat)
    (hden : 0 < den0) (he0_lo : -1074 ≤ e0) (he0_hi : e0 + 1 ≤ 971)
    (hnum_lt0 : num0 < two53 * den0)
    (hsub : e0 > -1074 → two52 * den0 ≤ 2 * num0)
    (hid : num0 * 2 ^ (e0 + 1074).toNat * exD = exN * den0) :
    f64IsFinite (roundStep false e0 num0 den0) = true ∧
    f64IsNonNeg (roundStep false e0 num0 den0) = true ∧
    f64Canonical (roundStep false e0 num0 den0) = true ∧
    2 * two53 * (f64Scaled1074 (roundStep false e0 num0 den0) * (exD : Int) - (exN : Int)).natAbs ≤
      2 * exN + two53 * exD := by
  unfold roundStep
  dsimp only
  split
  · next hsh =>
    have hnum_lt' : num0 < two52 * den0 := by
      have hdm := Nat.div_add_mod num0 den0
      have hmod := Nat.mod_lt num0 hden
      have : den0 * (num0 / den0) ≤ den0 * (two52 - 1) := Nat.mul_le_mul_left den0 (by omega)
      simp only [two52] at *
      omega
    have h2num : num0 <<< 1 = 2 * num0 := by rw [Nat.shiftLeft_eq]; omega
    have hnum1_lt : num0 <<< 1 < two53 * den0 := by
      rw [h2num]; simp only [two52, two53] at *; omega
    have hid1 : (num0 <<< 1) * 2 ^ ((e0 - 1) + 1074).toNat * exD = exN * den0 := by
      rw [h2num]
      have hepow : (e0 + 1074).toNat = ((e0 - 1) + 1074).toNat + 1 := by omega
      calc 2 * num0 * 2 ^ ((e0 - 1) + 1074).toNat * exD
          = num0 * (2 ^ ((e0 - 1) + 1074).toNat * 2) * exD := by
              rw [Nat.mul_comm 2 num0, Nat.mul_assoc num0 2 (2 ^ ((e0 - 1) + 1074).toNat), Nat.mul_comm 2 (2 ^ ((e0 - 1) + 1074).toNat)]
        _ = num0 * 2 ^ (e0 + 1074).toNat * exD := by rw [← Nat.pow_one 2, ← Nat.pow_add, Nat.pow_one, ← hepow]
        _ = exN * den0 := hid
    exact roundFinish_scaled1074_error (e0 - 1) (num0 <<< 1) den0 exN exD hden (by omega) (by omega) hnum1_lt (fun _ => by rw [h2num]; exact hsub hsh.2) hid1
  · next hsh =>
    have hnorm : e0 > -1074 → two52 * den0 ≤ num0 := by
      intro he
      by_cases hlt : num0 / den0 < two52
      · exfalso; exact hsh ⟨hlt, he⟩
      · exact (Nat.le_div_iff_mul_le hden).mp (by omega)
    exact roundFinish_scaled1074_error e0 num0 den0 exN exD hden he0_lo he0_hi hnum_lt0 hnorm hid

theorem roundRatio_scaled1074_error (num den : Nat) (exp : Int)
    (hden : 0 < den)
    (hexp : exp + (natLog2 num : Int) - (natLog2 den : Int) - 51 ≤ 971) :
    let res := roundRatio false num den exp
    let exN := scale2Num num (exp + 1074)
    let exD := scale2Den den (exp + 1074)
    f64IsFinite res = true ∧
    f64IsNonNeg res = true ∧
    f64Canonical res = true ∧
    2 * two53 * (f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs ≤ 2 * exN + two53 * exD := by
  by_cases hnz : num = 0
  · subst hnz
    have hex_z : scale2Num 0 (exp + 1074) = 0 := by unfold scale2Num; split <;> simp
    simp [roundRatio, hex_z, f64IsFinite, f64IsNonNeg, f64Canonical, f64Scaled1074]
  · have hnum_pos : 0 < num := by omega
    unfold roundRatio
    have hnum_b : (num == 0) = false := by simp [hnz]
    have hden_b : (den == 0) = false := by simp; omega
    simp only [hnum_b, hden_b, Bool.false_eq_true, ↓reduceIte]
    let diff : Int := (natLog2 num : Int) - (natLog2 den : Int)
    let e0 : Int := max (-1074) (exp + diff - 52)
    let s0 : Int := exp - e0
    let num0 := if s0 ≥ 0 then num <<< s0.toNat else num
    let den0 := if s0 ≥ 0 then den else den <<< (-s0).toNat
    have hden_pos0 : 0 < den0 := by
      dsimp only [den0]; split
      · exact hden
      · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hden (Nat.pow_pos (by decide))
    have hnum_lt : num < 2 ^ (natLog2 num + 1) := lt_pow_succ_natLog2 num
    have hden_ge : 2 ^ natLog2 den ≤ den := pow_natLog2_le den hden
    have hnum_lt0 : num0 < two53 * den0 := by
      dsimp only [num0, den0]
      split
      · next hs =>
        have hs_nat : s0.toNat + natLog2 num + 1 ≤ 53 + natLog2 den := by omega
        rw [Nat.shiftLeft_eq]
        have hpow : 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat ≤ 2 ^ (53 + natLog2 den) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : num * 2 ^ s0.toNat < 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat :=
          Nat.mul_lt_mul_of_pos_right hnum_lt (Nat.pow_pos (by decide))
        have h2 : two53 * den ≥ 2 ^ 53 * 2 ^ natLog2 den := by
          rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_ge
        have hpow2 : 2 ^ (53 + natLog2 den) = 2 ^ 53 * 2 ^ natLog2 den := Nat.pow_add 2 53 (natLog2 den)
        omega
      · next hs =>
        have hs_neg : (-s0).toNat + natLog2 den + 53 ≥ natLog2 num + 1 := by omega
        rw [Nat.shiftLeft_eq]
        have hpow : 2 ^ (natLog2 num + 1) ≤ 2 ^ (53 + (natLog2 den + (-s0).toNat)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hpow2 : 2 ^ (53 + (natLog2 den + (-s0).toNat)) =
            2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
          rw [Nat.pow_add, Nat.pow_add]
        have hden_mul : 2 ^ natLog2 den * 2 ^ (-s0).toNat ≤ den * 2 ^ (-s0).toNat :=
          Nat.mul_le_mul_right _ hden_ge
        have hmul_two : two53 * (den * 2 ^ (-s0).toNat) ≥ 2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
          rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_mul
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnum_lt hpow) (by rw [hpow2]; exact hmul_two)
    have hnum_ge := pow_natLog2_le num hnum_pos
    have hden_lt := lt_pow_succ_natLog2 den
    have hsub : e0 > -1074 → two52 * den0 ≤ 2 * num0 := by
      intro he0_gt
      have hs0_eq : s0 = 52 - diff := by omega
      dsimp only [num0, den0]; split
      · next hs =>
        have hnat : s0.toNat + natLog2 num = 52 + natLog2 den := by omega
        rw [Nat.shiftLeft_eq]
        have hden2 : two52 * den < 2 ^ 52 * 2 ^ (natLog2 den + 1) := by
          rw [two52_pow_eq]; exact Nat.mul_lt_mul_of_pos_left hden_lt (Nat.pow_pos (by decide))
        have hpow : 2 ^ 52 * 2 ^ (natLog2 den + 1) = 2 * (2 ^ natLog2 num * 2 ^ s0.toNat) := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
          congr 1; omega
        have hnum2 : 2 ^ natLog2 num * 2 ^ s0.toNat ≤ num * 2 ^ s0.toNat :=
          Nat.mul_le_mul_right _ hnum_ge
        omega
      · next hs =>
        have hnat : (-s0).toNat + natLog2 den + 52 = natLog2 num := by omega
        rw [Nat.shiftLeft_eq]
        have hden2 : two52 * (den * 2 ^ (-s0).toNat) < 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) := by
          rw [two52_pow_eq]
          exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hden_lt (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
        have hpow : 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) = 2 * 2 ^ natLog2 num := by
          rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
          congr 1; omega
        omega
    have hid := roundRatio_scaled_identity num den exp
    exact roundStep_scaled1074_error e0 num0 den0 (scale2Num num (exp + 1074)) (scale2Den den (exp + 1074))
      hden_pos0 (Int.le_max_left _ _) (by omega) hnum_lt0 hsub hid

private theorem roundFinish_even_sig (e1 : Int) (q1 r1 den0 : Nat)
    (hq : q1 < two53) (hlo : -1074 ≤ e1) (he : e1 + 1 ≤ 971) :
    let roundUp := r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
    let q2 := if roundUp then q1 + 1 else q1
    f64IsEvenSig (roundFinish false e1 q1 r1 den0) = decide (q2 % 2 = 0) := by
  unfold roundFinish
  dsimp only
  by_cases hup : r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  · simp only [hup, ↓reduceIte]
    by_cases heq : q1 + 1 = two53
    · have heq' : (q1 + 1 == two53) = true := by simp [heq]
      simp only [heq', ↓reduceIte]
      have h1 : ¬(e1 + 1 > 971) := by omega
      have h2 : (two52 == 0) = false := by decide
      have h3 : ¬(two52 ≥ two53) := by decide
      simp [roundFinalize, h1, h2, h3, f64IsEvenSig, heq]
      decide
    · have heq' : (q1 + 1 == two53) = false := by simp [heq]
      simp only [heq', Bool.false_eq_true, ↓reduceIte]
      have h1 : ¬(e1 > 971) := by omega
      have h2 : (q1 + 1 == 0) = false := by simp
      have h3 : ¬(q1 + 1 ≥ two53) := by omega
      simp [roundFinalize, h1, h2, h3, f64IsEvenSig]
      by_cases hmod : (q1 + 1) % 2 = 0 <;> simp [hmod]
  · simp only [hup, ↓reduceIte]
    have heq' : (q1 == two53) = false := by simp; omega
    simp only [heq', Bool.false_eq_true, ↓reduceIte]
    have h1 : ¬(e1 > 971) := by omega
    have h3 : ¬(two53 ≤ q1) := by omega
    by_cases hq0 : q1 = 0
    · simp [roundFinalize, h1, hq0, f64IsEvenSig]
    · have h2 : (q1 == 0) = false := by simp [hq0]
      simp [roundFinalize, h1, h2, h3, f64IsEvenSig]
      by_cases hmod : q1 % 2 = 0 <;> simp [hmod]

private theorem roundFinish_nearest (e1 : Int) (num1 den0 exN exD : Nat)
    (hden : 0 < den0) (hexD : 0 < exD) (he1_lo : -1074 ≤ e1) (he1_hi : e1 + 1 ≤ 971) (hnum1_lt : num1 < two53 * den0)
    (hnorm : e1 > -1074 → two52 * den0 ≤ num1) (hid1 : num1 * 2 ^ (e1 + 1074).toNat * exD = exN * den0)
    (w : F64) (hwc : f64Canonical w = true) (hwf : f64IsFinite w = true) (hwn : f64IsNonNeg w = true)
    (hne : f64Scaled1074 w ≠ f64Scaled1074 (roundFinish false e1 (num1 / den0) (num1 % den0) den0)) :
    let res := roundFinish false e1 (num1 / den0) (num1 % den0) den0
    (f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs ≤
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs ∧
    ((f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs =
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs →
      f64IsEvenSig res = true ∧ f64IsEvenSig w = false) := by
  have hq1_lt : num1 / den0 < two53 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnum1_lt)
  have hrf := roundFinish_nonneg_finite_eq e1 (num1 / den0) (num1 % den0) den0 hq1_lt he1_lo he1_hi
  have hev := roundFinish_even_sig e1 (num1 / den0) (num1 % den0) den0 hq1_lt he1_lo he1_hi
  dsimp only
  rw [hrf.2.2] at hne ⊢
  let q1 := num1 / den0
  let r1 := num1 % den0
  let roundUp := r1 * 2 > den0 ∨ (r1 * 2 == den0) = true ∧ (q1 % 2 == 1) = true
  let q2 := if roundUp then q1 + 1 else q1
  let P2 : Nat := 2 ^ (e1 + 1074).toNat
  have hP2_pos : 0 < P2 := Nat.pow_pos (by decide)
  have hP2_i : (2 : Int) ^ (e1 + 1074).toNat = (P2 : Int) := by dsimp only [P2]; rw [Int.natCast_pow]; rfl
  have hdm : q1 * den0 + r1 = num1 := by
    have := Nat.div_add_mod num1 den0
    rw [Nat.mul_comm] at this; exact this
  have hr1_lt : r1 < den0 := Nat.mod_lt num1 hden
  have hzw : (∃ wNat : Nat, f64Scaled1074 w = (wNat : Int) ∧
      (w = .zero false ∨ w = .zero true ∨ ∃ sw ew, w = .finite false sw ew ∧ wNat = sw * 2 ^ (ew + 1074).toNat)) := by
    cases w with
    | zero neg => cases neg <;> exact ⟨0, rfl, by simp⟩
    | finite neg sw ew =>
      have hnf : neg = false := by simpa [f64IsNonNeg] using hwn
      subst hnf
      refine ⟨sw * 2 ^ (ew + 1074).toNat, ?_, Or.inr (Or.inr ⟨sw, ew, rfl, rfl⟩)⟩
      simp [f64Scaled1074, Int.natCast_mul, Int.natCast_pow]
    | inf _ => simp [f64IsFinite] at hwf
    | nan => simp [f64IsFinite] at hwf
  rcases hzw with ⟨wNat, hw_eq, hw_shape⟩
  rw [hw_eq] at hne ⊢
  rw [hP2_i] at hne ⊢
  have hq2_eq : (↑(if num1 % den0 * 2 > den0 ∨ (num1 % den0 * 2 == den0) = true ∧ (num1 / den0 % 2 == 1) = true
      then num1 / den0 + 1 else num1 / den0) : Int) = (q2 : Int) := rfl
  rw [hq2_eq] at hne ⊢
  have hne_nat : wNat ≠ q2 * P2 := by
    intro h; apply hne; rw [h, Int.natCast_mul]
  let dz := ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)).natAbs
  let dw := ((wNat : Int) * (exD : Int) - (exN : Int)).natAbs
  let Az := ((q2 : Int) * (den0 : Int) - (num1 : Int)).natAbs * P2
  let Aw := ((wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int)).natAbs
  have hid_i : (num1 : Int) * (P2 : Int) * (exD : Int) = (exN : Int) * (den0 : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_mul, hid1]
  have hdz_eq : den0 * dz = Az * exD := by
    have h1 : (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int)) =
        ((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int) := by
      calc (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int))
          = (den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int)) - (den0 : Int) * (exN : Int) := Int.mul_sub _ _ _
        _ = (q2 : Int) * (den0 : Int) * (P2 : Int) * (exD : Int) - (exN : Int) * (den0 : Int) := by
            rw [← Int.mul_assoc (den0 : Int) ((q2 : Int) * (P2 : Int)) (exD : Int),
                ← Int.mul_assoc (den0 : Int) (q2 : Int) (P2 : Int),
                Int.mul_comm (den0 : Int) (q2 : Int), Int.mul_comm (den0 : Int) (exN : Int)]
        _ = (q2 : Int) * (den0 : Int) * (P2 : Int) * (exD : Int) - (num1 : Int) * (P2 : Int) * (exD : Int) := by rw [← hid_i]
        _ = ((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int) := by rw [← Int.sub_mul, ← Int.sub_mul]
    have h2 : ((den0 : Int) * ((q2 : Int) * (P2 : Int) * (exD : Int) - (exN : Int))).natAbs = den0 * dz := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : (((q2 : Int) * (den0 : Int) - (num1 : Int)) * (P2 : Int) * (exD : Int)).natAbs = Az * exD := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [← h2, h1, h3]
  have hdw_eq : den0 * dw = Aw * exD := by
    have h1 : (den0 : Int) * ((wNat : Int) * (exD : Int) - (exN : Int)) =
        ((wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int)) * (exD : Int) := by
      calc (den0 : Int) * ((wNat : Int) * (exD : Int) - (exN : Int))
          = (den0 : Int) * ((wNat : Int) * (exD : Int)) - (den0 : Int) * (exN : Int) := Int.mul_sub _ _ _
        _ = (wNat : Int) * (den0 : Int) * (exD : Int) - (exN : Int) * (den0 : Int) := by
            rw [← Int.mul_assoc (den0 : Int) (wNat : Int) (exD : Int), Int.mul_comm (den0 : Int) (wNat : Int), Int.mul_comm (den0 : Int) (exN : Int)]
        _ = (wNat : Int) * (den0 : Int) * (exD : Int) - (num1 : Int) * (P2 : Int) * (exD : Int) := by rw [← hid_i]
        _ = ((wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int)) * (exD : Int) := by rw [← Int.sub_mul]
    have h2 : ((den0 : Int) * ((wNat : Int) * (exD : Int) - (exN : Int))).natAbs = den0 * dw := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : (((wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int)) * (exD : Int)).natAbs = Aw * exD := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [← h2, h1, h3]
  have heven_of_q2 : q2 % 2 = 0 → f64IsEvenSig (roundFinish false e1 q1 r1 den0) = true := by
    intro hq; rw [hev]; exact decide_eq_true hq
  have hcanon_small : ∀ {sw : Nat} {ew : Int},
      w = .finite false sw ew → ew < e1 →
      wNat = sw * 2 ^ (ew + 1074).toNat →
      wNat < two52 * P2 := by
    intro sw ew hw hwlt hwnat
    have hwc' := hwc
    rw [hw] at hwc'
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwc'
    have h252_lt : two52 < two53 := by decide
    have hsw : sw < two53 := by omega
    have hew_lo : -1074 ≤ ew := by omega
    have hsplit : (e1 + 1074).toNat = ((ew + 1074).toNat + 1) + ((e1 - ew - 1).toNat) := by omega
    have h253 : two53 = 2 * two52 := by decide
    have h1 : sw * 2 ^ (ew + 1074).toNat < 2 * two52 * 2 ^ (ew + 1074).toNat := by
      rw [← h253]; exact Nat.mul_lt_mul_of_pos_right hsw (Nat.pow_pos (by decide))
    have h2 : 2 * two52 * 2 ^ (ew + 1074).toNat = two52 * 2 ^ ((ew + 1074).toNat + 1) := by
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm 2 two52, Nat.mul_assoc two52 2 _, Nat.mul_comm 2 (2 ^ (ew + 1074).toNat)]
    have h3 : two52 * 2 ^ ((ew + 1074).toNat + 1) ≤ two52 * P2 := by
      dsimp only [P2]
      exact Nat.mul_le_mul_left two52 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    omega
  have hcore : Az ≤ Aw ∧ (Az = Aw → q2 % 2 = 0 ∧ f64IsEvenSig w = false) := by
    by_cases hgt : wNat > q2 * P2
    · have hw_ge_succ : wNat ≥ (q2 + 1) * P2 := by
        rcases hw_shape with rfl | rfl | ⟨sw, ew, rfl, hwnat⟩
        · simp [f64Scaled1074] at hw_eq; omega
        · simp [f64Scaled1074] at hw_eq; omega
        · by_cases hew : ew ≥ e1
          · have hsplit : (ew + 1074).toNat = (ew - e1).toNat + (e1 + 1074).toNat := by omega
            have hmul : (sw * 2 ^ (ew - e1).toNat) * P2 = wNat := by
              rw [hwnat, hsplit, Nat.pow_add, Nat.mul_assoc]
            have hq_lt : q2 < sw * 2 ^ (ew - e1).toNat := by
              by_cases hle : sw * 2 ^ (ew - e1).toNat ≤ q2
              · exfalso
                have := Nat.mul_le_mul_right P2 hle
                omega
              · omega
            have hge1 : q2 + 1 ≤ sw * 2 ^ (ew - e1).toNat := by omega
            have := Nat.mul_le_mul_right P2 hge1
            omega
          · have he1_gt : e1 > -1074 := by
              have hwc' := hwc
              simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwc'
              omega
            have hsmall := hcanon_small rfl (by omega) hwnat
            have hq1_ge := hnorm he1_gt
            have hq1_ge2 : two52 ≤ q1 := (Nat.le_div_iff_mul_le hden).mpr hq1_ge
            have hq2_ge : two52 ≤ q2 := by
              dsimp only [q2]; split <;> omega
            have := Nat.mul_le_mul_right P2 hq2_ge
            omega
      have hw_gt_num1 : num1 * P2 < wNat * den0 := by
        have h1 : num1 < (q2 + 1) * den0 := by
          dsimp only [q2]; split
          · rw [← hdm, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
          · rw [← hdm, Nat.add_mul, Nat.one_mul]; omega
        have h2 := Nat.mul_lt_mul_of_pos_right h1 hP2_pos
        have h3 := Nat.mul_le_mul_right den0 hw_ge_succ
        have h4 : (q2 + 1) * den0 * P2 = (q2 + 1) * P2 * den0 := Nat.mul_right_comm (q2 + 1) den0 P2
        omega
      have hAw_eq : Aw = wNat * den0 - num1 * P2 := by
        dsimp only [Aw]
        have hsub : (wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int) = ((wNat * den0 - num1 * P2 : Nat) : Int) := by
          rw [Int.ofNat_sub (Nat.le_of_lt hw_gt_num1), Int.natCast_mul, Int.natCast_mul]
        rw [hsub, Int.natAbs_natCast]
      by_cases hu : roundUp
      · have hq2_e : q2 = q1 + 1 := by simp [q2, hu]
        have h2r : r1 * 2 ≥ den0 := by
          rcases hu with hg | ⟨heq, _⟩
          · omega
          · have : r1 * 2 = den0 := by simpa using heq
            omega
        have hnum_lt : num1 < q2 * den0 := by rw [← hdm, hq2_e, Nat.add_mul, Nat.one_mul]; omega
        have hAz_eq : Az = (den0 - r1) * P2 := by
          dsimp only [Az]
          have hd : (q2 : Int) * (den0 : Int) - (num1 : Int) = ((den0 - r1 : Nat) : Int) := by
            have : ((den0 - r1 : Nat) : Int) = (den0 : Int) - (r1 : Int) := Int.ofNat_sub (by omega)
            have hq2i : (q2 : Int) * (den0 : Int) = (q1 : Int) * (den0 : Int) + (den0 : Int) := by
              rw [hq2_e, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
            have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
            omega
          rw [hd, Int.natAbs_natCast]
        have hAw_lb : (2 * den0 - r1) * P2 ≤ Aw := by
          rw [hAw_eq]
          have h1 : (q2 + 1) * P2 * den0 ≤ wNat * den0 := Nat.mul_le_mul_right den0 hw_ge_succ
          have h2 : (q2 + 1) * P2 * den0 - num1 * P2 = (2 * den0 - r1) * P2 := by
            rw [Nat.mul_right_comm (q2 + 1) P2 den0, ← Nat.sub_mul, ← hdm, hq2_e, Nat.add_mul, Nat.add_mul, Nat.one_mul]
            congr 1; omega
          omega
        have hlt_strict : Az < Aw := by
          rw [hAz_eq]
          have h1 : (den0 - r1) * P2 < (2 * den0 - r1) * P2 :=
            Nat.mul_lt_mul_of_pos_right (by omega) hP2_pos
          omega
        exact ⟨Nat.le_of_lt hlt_strict, fun he => by omega⟩
      · have hq2_e : q2 = q1 := by simp [q2, hu]
        have h2r : r1 * 2 ≤ den0 := by
          by_cases hg : r1 * 2 > den0
          · exfalso; exact hu (Or.inl hg)
          · omega
        have hAz_eq : Az = r1 * P2 := by
          dsimp only [Az]
          have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
          have hd : (q2 : Int) * (den0 : Int) - (num1 : Int) = -(r1 : Int) := by
            rw [hq2_e]; omega
          rw [hd, Int.natAbs_neg, Int.natAbs_natCast]
        have hAw_lb : (den0 - r1) * P2 ≤ Aw := by
          rw [hAw_eq]
          have h1 : (q2 + 1) * P2 * den0 ≤ wNat * den0 := Nat.mul_le_mul_right den0 hw_ge_succ
          have h2 : (q2 + 1) * P2 * den0 - num1 * P2 = (den0 - r1) * P2 := by
            rw [Nat.mul_right_comm (q2 + 1) P2 den0, ← Nat.sub_mul, ← hdm, hq2_e, Nat.add_mul, Nat.one_mul]
            congr 1; omega
          omega
        have hle : Az ≤ Aw := by
          rw [hAz_eq]
          have : r1 * P2 ≤ (den0 - r1) * P2 := Nat.mul_le_mul_right P2 (by omega)
          omega
        refine ⟨hle, ?_⟩
        intro heq
        have hr_mid : r1 * 2 = den0 := by
          rw [hAz_eq] at heq
          have : r1 * P2 ≥ (den0 - r1) * P2 := by omega
          have := Nat.le_of_mul_le_mul_right this hP2_pos
          omega
        have hq1_even : q1 % 2 = 0 := by
          by_cases hodd : q1 % 2 = 1
          · exfalso; apply hu; right; constructor <;> simp [hr_mid, hodd]
          · omega
        have hq2_even : q2 % 2 = 0 := by rw [hq2_e]; exact hq1_even
        refine ⟨hq2_even, ?_⟩
        have hw_exact : wNat = (q2 + 1) * P2 := by
          have hAw_exact : Aw = r1 * P2 := by rw [← heq, hAz_eq]
          rw [hAw_eq] at hAw_exact
          have hhr : den0 - r1 = r1 := by omega
          have h2 : (q2 + 1) * P2 * den0 - num1 * P2 = r1 * P2 := by
            rw [Nat.mul_right_comm (q2 + 1) P2 den0, ← Nat.sub_mul, ← hdm, hq2_e, Nat.add_mul, Nat.one_mul, ← hhr]
            congr 1; omega
          have h3 : wNat * den0 = (q2 + 1) * P2 * den0 := by omega
          exact Nat.eq_of_mul_eq_mul_right hden h3
        rcases hw_shape with rfl | rfl | ⟨sw, ew, rfl, hwnat⟩
        · simp [f64Scaled1074] at hw_eq
          have hwn0 : wNat = 0 := by omega
          rw [hwn0] at hw_exact
          have := Nat.mul_pos (show 0 < q2 + 1 by omega) hP2_pos
          omega
        · simp [f64Scaled1074] at hw_eq
          have hwn0 : wNat = 0 := by omega
          rw [hwn0] at hw_exact
          have := Nat.mul_pos (show 0 < q2 + 1 by omega) hP2_pos
          omega
        · have hew_eq : ew = e1 := by
            by_cases hew_lt : ew < e1
            · exfalso
              have he1_gt : e1 > -1074 := by
                have hwc' := hwc
                simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwc'
                omega
              have hsmall := hcanon_small rfl hew_lt hwnat
              have hq1_ge := hnorm he1_gt
              have hq1_ge2 : two52 ≤ q1 := (Nat.le_div_iff_mul_le hden).mpr hq1_ge
              have : wNat < (q2 + 1) * P2 := by
                have := Nat.mul_le_mul_right P2 (show two52 ≤ q2 + 1 by omega)
                omega
              omega
            · by_cases hew_gt : ew > e1
              · exfalso
                have hsplit : (ew + 1074).toNat = (ew - e1).toNat + (e1 + 1074).toNat := by omega
                have hmul : (sw * 2 ^ (ew - e1).toNat) * P2 = (q2 + 1) * P2 := by
                  rw [← hw_exact, hwnat, hsplit, Nat.pow_add, Nat.mul_assoc]
                have hsw_eq : sw * 2 ^ (ew - e1).toNat = q2 + 1 := Nat.eq_of_mul_eq_mul_right hP2_pos hmul
                have hev_pow : 2 ∣ 2 ^ (ew - e1).toNat := by
                  have hpos : (ew - e1).toNat = ((ew - e1).toNat - 1) + 1 := by omega
                  rw [hpos, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_left 2 _
                have hev_prod : (sw * 2 ^ (ew - e1).toNat) % 2 = 0 :=
                  Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hev_pow (Nat.dvd_mul_left _ _))
                rw [hsw_eq] at hev_prod
                omega
              · omega
          subst hew_eq
          have hsw_eq : sw = q2 + 1 := Nat.eq_of_mul_eq_mul_right hP2_pos (by rw [← hwnat, hw_exact])
          simp only [f64IsEvenSig, hsw_eq, beq_eq_false_iff_ne, ne_eq]; omega
    · have hw_lt : wNat < q2 * P2 := by omega
      by_cases hb1 : q2 = two52 ∧ e1 > -1074
      · have hq1_ge := hnorm hb1.2
        have hq1_ge2 : two52 ≤ q1 := (Nat.le_div_iff_mul_le hden).mpr hq1_ge
        have hq2_eq' : q2 = q1 := by
          by_cases hu : roundUp
          · exfalso; have hq2v : q2 = q1 + 1 := by simp [q2, hu]
            omega
          · simp [q2, hu]
        have hu_false : ¬roundUp := by
          intro hu; dsimp only [q2] at hq2_eq'; simp [hu] at hq2_eq'
        have h2r : r1 * 2 ≤ den0 := by
          by_cases hg : r1 * 2 > den0
          · exfalso; exact hu_false (Or.inl hg)
          · omega
        have hAz_eq : Az = r1 * P2 := by
          dsimp only [Az]
          have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
          have hd : (q2 : Int) * (den0 : Int) - (num1 : Int) = -(r1 : Int) := by
            rw [hq2_eq']; omega
          rw [hd, Int.natAbs_neg, Int.natAbs_natCast]
        have hw_lt_num1 : wNat * den0 < num1 * P2 := by
          have h1 := Nat.mul_lt_mul_of_pos_right hw_lt hden
          have h2 : q2 * P2 * den0 ≤ num1 * P2 := by
            rw [hq2_eq', Nat.mul_right_comm q1 P2 den0, ← hdm]
            exact Nat.mul_le_mul_right P2 (Nat.le_add_right _ _)
          omega
        have hAw_eq : Aw = num1 * P2 - wNat * den0 := by
          dsimp only [Aw]
          have hsub : (wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int) = -((num1 * P2 - wNat * den0 : Nat) : Int) := by
            have hcast : ((num1 * P2 - wNat * den0 : Nat) : Int) = (num1 : Int) * (P2 : Int) - (wNat : Int) * (den0 : Int) := by
              rw [Int.ofNat_sub (Nat.le_of_lt hw_lt_num1), Int.natCast_mul, Int.natCast_mul]
            rw [hcast]
            omega
          rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
        have hlt_strict : Az < Aw := by
          rw [hAz_eq, hAw_eq]
          have h1 : num1 * P2 = q2 * P2 * den0 + r1 * P2 := by
            rw [← hdm, Nat.add_mul, hq2_eq', Nat.mul_right_comm q1 den0 P2]
          have h2 : wNat * den0 + den0 ≤ q2 * P2 * den0 := by
            have := Nat.mul_le_mul_right den0 (show wNat + 1 ≤ q2 * P2 by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; exact this
          omega
        exact ⟨Nat.le_of_lt hlt_strict, fun he => by omega⟩
      · have hw_le_pred : wNat ≤ (q2 - 1) * P2 := by
          by_cases he1074 : e1 = -1074
          · have hp2 : P2 = 1 := by simp [P2, he1074]
            rw [hp2] at hw_lt ⊢; omega
          · have he1_gt : e1 > -1074 := by omega
            have hq1_ge2 : two52 ≤ q1 := (Nat.le_div_iff_mul_le hden).mpr (hnorm he1_gt)
            have hq2_gt : two52 < q2 := by
              have : two52 ≤ q2 := by dsimp only [q2]; split <;> omega
              omega
            rcases hw_shape with rfl | rfl | ⟨sw, ew, rfl, hwnat⟩
            · simp [f64Scaled1074] at hw_eq; omega
            · simp [f64Scaled1074] at hw_eq; omega
            · by_cases hew : ew ≥ e1
              · have hsplit : (ew + 1074).toNat = (ew - e1).toNat + (e1 + 1074).toNat := by omega
                have hmul : (sw * 2 ^ (ew - e1).toNat) * P2 = wNat := by
                  rw [hwnat, hsplit, Nat.pow_add, Nat.mul_assoc]
                have hsw_lt : sw * 2 ^ (ew - e1).toNat < q2 := by
                  by_cases hge : q2 ≤ sw * 2 ^ (ew - e1).toNat
                  · exfalso
                    have := Nat.mul_le_mul_right P2 hge
                    omega
                  · omega
                exact hmul ▸ Nat.mul_le_mul_right P2 (by omega)
              · have hsmall := hcanon_small rfl (by omega) hwnat
                have := Nat.mul_le_mul_right P2 (show two52 ≤ q2 - 1 by omega)
                omega
        by_cases hu : roundUp
        · have hq2_e : q2 = q1 + 1 := by simp [q2, hu]
          have h2r : r1 * 2 ≥ den0 := by
            rcases hu with hg | ⟨heq, _⟩
            · omega
            · have : r1 * 2 = den0 := by simpa using heq
              omega
          have hAz_eq : Az = (den0 - r1) * P2 := by
            dsimp only [Az]
            have hq2i : (q2 : Int) * (den0 : Int) = (q1 : Int) * (den0 : Int) + (den0 : Int) := by
              rw [hq2_e, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
            have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
            have hd : (q2 : Int) * (den0 : Int) - (num1 : Int) = ((den0 - r1 : Nat) : Int) := by
              have : ((den0 - r1 : Nat) : Int) = (den0 : Int) - (r1 : Int) := Int.ofNat_sub (by omega)
              omega
            rw [hd, Int.natAbs_natCast]
          have hw_le_q1 : wNat ≤ q1 * P2 := by
            have hqm : q2 - 1 = q1 := by rw [hq2_e]; exact Nat.add_sub_cancel q1 1
            rwa [hqm] at hw_le_pred
          have hq1_le_num1 : q1 * P2 * den0 ≤ num1 * P2 := by
            rw [← hdm, Nat.add_mul, Nat.mul_right_comm q1 den0 P2]
            exact Nat.le_add_right _ _
          have hw_le_num1 : wNat * den0 ≤ num1 * P2 :=
            Nat.le_trans (Nat.mul_le_mul_right den0 hw_le_q1) hq1_le_num1
          have hAw_eq : Aw = num1 * P2 - wNat * den0 := by
            dsimp only [Aw]
            have hsub : (wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int) = -((num1 * P2 - wNat * den0 : Nat) : Int) := by
              have hcast : ((num1 * P2 - wNat * den0 : Nat) : Int) = (num1 : Int) * (P2 : Int) - (wNat : Int) * (den0 : Int) := by
                rw [Int.ofNat_sub hw_le_num1, Int.natCast_mul, Int.natCast_mul]
              rw [hcast]
              omega
            rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
          have hAw_lb : r1 * P2 ≤ Aw := by
            rw [hAw_eq]
            have h1 : wNat * den0 ≤ q1 * P2 * den0 := Nat.mul_le_mul_right den0 hw_le_q1
            have h2 : num1 * P2 - q1 * P2 * den0 = r1 * P2 := by
              rw [← hdm, Nat.add_mul, Nat.mul_right_comm q1 den0 P2]; omega
            omega
          have hle : Az ≤ Aw := by
            rw [hAz_eq]
            have : (den0 - r1) * P2 ≤ r1 * P2 := Nat.mul_le_mul_right P2 (by omega)
            omega
          refine ⟨hle, ?_⟩
          intro heq
          have hr_mid : r1 * 2 = den0 := by
            rw [hAz_eq] at heq
            have : r1 * P2 ≤ (den0 - r1) * P2 := by omega
            have := Nat.le_of_mul_le_mul_right this hP2_pos
            omega
          have hq1_odd : q1 % 2 = 1 := by
            have hgt_f : ¬(r1 * 2 > den0) := by omega
            rcases hu with hgt | ⟨_, hodd⟩
            · omega
            · simpa using hodd
          have hq2_even : q2 % 2 = 0 := by rw [hq2_e]; omega
          refine ⟨hq2_even, ?_⟩
          have hw_exact : wNat = q1 * P2 := by
            have hAw_exact : Aw = (den0 - r1) * P2 := by rw [← heq, hAz_eq]
            rw [hAw_eq] at hAw_exact
            have h2 : num1 * P2 - q1 * P2 * den0 = r1 * P2 := by
              rw [← hdm, Nat.add_mul, Nat.mul_right_comm q1 den0 P2]; omega
            have h3 : r1 * P2 = (den0 - r1) * P2 := by
              congr 1; omega
            have h4 : wNat * den0 = q1 * P2 * den0 := by omega
            exact Nat.eq_of_mul_eq_mul_right hden h4
          have hq1_pos : 0 < q1 := by
            by_cases hz : q1 = 0
            · exfalso; rw [hz] at hq1_odd; exact absurd hq1_odd (by decide)
            · exact Nat.pos_of_ne_zero hz
          rcases hw_shape with rfl | rfl | ⟨sw, ew, rfl, hwnat⟩
          · simp [f64Scaled1074] at hw_eq
            have hwn0 : wNat = 0 := by omega
            rw [hwn0] at hw_exact
            have := Nat.mul_pos hq1_pos hP2_pos
            omega
          · simp [f64Scaled1074] at hw_eq
            have hwn0 : wNat = 0 := by omega
            rw [hwn0] at hw_exact
            have := Nat.mul_pos hq1_pos hP2_pos
            omega
          · have hew_eq : ew = e1 := by
              by_cases hew_lt : ew < e1
              · exfalso
                have he1_gt : e1 > -1074 := by
                  have hwc' := hwc
                  simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hwc'
                  omega
                have hsmall := hcanon_small rfl hew_lt hwnat
                have hq1_ge := hnorm he1_gt
                have hq1_ge2 : two52 ≤ q1 := (Nat.le_div_iff_mul_le hden).mpr hq1_ge
                have := Nat.mul_le_mul_right P2 hq1_ge2
                omega
              · by_cases hew_gt : ew > e1
                · exfalso
                  have hsplit : (ew + 1074).toNat = (ew - e1).toNat + (e1 + 1074).toNat := by omega
                  have hmul : (sw * 2 ^ (ew - e1).toNat) * P2 = q1 * P2 := by
                    rw [← hw_exact, hwnat, hsplit, Nat.pow_add, Nat.mul_assoc]
                  have hsw_eq : sw * 2 ^ (ew - e1).toNat = q1 := Nat.eq_of_mul_eq_mul_right hP2_pos hmul
                  have hev_pow : 2 ∣ 2 ^ (ew - e1).toNat := by
                    have hpos : (ew - e1).toNat = ((ew - e1).toNat - 1) + 1 := by omega
                    rw [hpos, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_left 2 _
                  have hev_prod : (sw * 2 ^ (ew - e1).toNat) % 2 = 0 :=
                    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans hev_pow (Nat.dvd_mul_left _ _))
                  rw [hsw_eq] at hev_prod
                  omega
                · omega
            subst hew_eq
            have hsw_eq : sw = q1 := Nat.eq_of_mul_eq_mul_right hP2_pos (by rw [← hwnat, hw_exact])
            simp [f64IsEvenSig, hsw_eq, hq1_odd]
        · have hq2_e : q2 = q1 := by simp [q2, hu]
          have hAz_eq : Az = r1 * P2 := by
            dsimp only [Az]
            have hdm_i : (q1 : Int) * (den0 : Int) + (r1 : Int) = (num1 : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
            have hd : (q2 : Int) * (den0 : Int) - (num1 : Int) = -(r1 : Int) := by
              rw [hq2_e]; omega
            rw [hd, Int.natAbs_neg, Int.natAbs_natCast]
          have h2r : r1 * 2 ≤ den0 := by
            by_cases hg : r1 * 2 > den0
            · exfalso; exact hu (Or.inl hg)
            · omega
          have hw_lt_num1 : wNat * den0 < num1 * P2 := by
            have h1 := Nat.mul_lt_mul_of_pos_right hw_lt hden
            have h2 : q2 * P2 * den0 ≤ num1 * P2 := by
              rw [hq2_e, Nat.mul_right_comm q1 P2 den0, ← hdm]
              exact Nat.mul_le_mul_right P2 (Nat.le_add_right _ _)
            omega
          have hAw_eq : Aw = num1 * P2 - wNat * den0 := by
            dsimp only [Aw]
            have hsub : (wNat : Int) * (den0 : Int) - (num1 : Int) * (P2 : Int) = -((num1 * P2 - wNat * den0 : Nat) : Int) := by
              have hcast : ((num1 * P2 - wNat * den0 : Nat) : Int) = (num1 : Int) * (P2 : Int) - (wNat : Int) * (den0 : Int) := by
                rw [Int.ofNat_sub (Nat.le_of_lt hw_lt_num1), Int.natCast_mul, Int.natCast_mul]
              rw [hcast]
              omega
            rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
          have hlt_strict : Az < Aw := by
            rw [hAz_eq, hAw_eq]
            have h1 : num1 * P2 = q2 * P2 * den0 + r1 * P2 := by
              rw [← hdm, Nat.add_mul, hq2_e, Nat.mul_right_comm q1 den0 P2]
            have h2 : wNat * den0 + den0 ≤ q2 * P2 * den0 := by
              have := Nat.mul_le_mul_right den0 (show wNat + 1 ≤ q2 * P2 by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            omega
          exact ⟨Nat.le_of_lt hlt_strict, fun he => by omega⟩
  constructor
  · have hmul : den0 * dz ≤ den0 * dw := by
      rw [hdz_eq, hdw_eq]
      exact Nat.mul_le_mul_right exD hcore.1
    exact Nat.le_of_mul_le_mul_left hmul hden
  · intro heq
    have heq' : dz = dw := heq
    have hmul : Az * exD = Aw * exD := by
      rw [← hdz_eq, ← hdw_eq, heq']
    have hAz_eq := Nat.eq_of_mul_eq_mul_right hexD hmul
    have ⟨hq2_ev, hw_odd⟩ := hcore.2 hAz_eq
    exact ⟨heven_of_q2 hq2_ev, hw_odd⟩

private theorem roundStep_nearest (e0 : Int) (num0 den0 exN exD : Nat)
    (hden : 0 < den0) (hexD : 0 < exD) (he0_lo : -1074 ≤ e0) (he0_hi : e0 + 1 ≤ 971)
    (hnum_lt0 : num0 < two53 * den0) (hsub : e0 > -1074 → two52 * den0 ≤ 2 * num0)
    (hid : num0 * 2 ^ (e0 + 1074).toNat * exD = exN * den0)
    (w : F64) (hwc : f64Canonical w = true) (hwf : f64IsFinite w = true) (hwn : f64IsNonNeg w = true)
    (hne : f64Scaled1074 w ≠ f64Scaled1074 (roundStep false e0 num0 den0)) :
    let res := roundStep false e0 num0 den0
    (f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs ≤
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs ∧
    ((f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs =
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs →
      f64IsEvenSig res = true ∧ f64IsEvenSig w = false) := by
  unfold roundStep at hne ⊢
  dsimp only at hne ⊢
  by_cases hsh : num0 / den0 < two52 ∧ e0 > -1074
  · simp only [hsh, and_self, ↓reduceIte] at hne ⊢
    have hnum_lt' : num0 < two52 * den0 := by
      have hdm := Nat.div_add_mod num0 den0
      have hmod := Nat.mod_lt num0 hden
      have : den0 * (num0 / den0) ≤ den0 * (two52 - 1) := Nat.mul_le_mul_left den0 (by omega)
      simp only [two52] at *
      omega
    have h2num : num0 <<< 1 = 2 * num0 := by rw [Nat.shiftLeft_eq]; omega
    have hnum1_lt : num0 <<< 1 < two53 * den0 := by
      rw [h2num]; simp only [two52, two53] at *; omega
    have hid1 : (num0 <<< 1) * 2 ^ ((e0 - 1) + 1074).toNat * exD = exN * den0 := by
      rw [h2num]
      have hepow : (e0 + 1074).toNat = ((e0 - 1) + 1074).toNat + 1 := by omega
      calc 2 * num0 * 2 ^ ((e0 - 1) + 1074).toNat * exD
          = num0 * (2 ^ ((e0 - 1) + 1074).toNat * 2) * exD := by
              rw [Nat.mul_comm 2 num0, Nat.mul_assoc num0 2 (2 ^ ((e0 - 1) + 1074).toNat), Nat.mul_comm 2 (2 ^ ((e0 - 1) + 1074).toNat)]
        _ = num0 * 2 ^ (e0 + 1074).toNat * exD := by rw [← Nat.pow_one 2, ← Nat.pow_add, Nat.pow_one, ← hepow]
        _ = exN * den0 := hid
    exact roundFinish_nearest (e0 - 1) (num0 <<< 1) den0 exN exD hden hexD (by omega) (by omega)
      hnum1_lt (fun _ => by rw [h2num]; exact hsub hsh.2) hid1 w hwc hwf hwn hne
  · simp only [hsh, ↓reduceIte] at hne ⊢
    have hnorm : e0 > -1074 → two52 * den0 ≤ num0 := by
      intro he
      by_cases hlt : num0 / den0 < two52
      · exfalso; exact hsh ⟨hlt, he⟩
      · exact (Nat.le_div_iff_mul_le hden).mp (by omega)
    exact roundFinish_nearest e0 num0 den0 exN exD hden hexD he0_lo he0_hi
      hnum_lt0 hnorm hid w hwc hwf hwn hne

theorem roundRatio_nearest (num den : Nat) (exp : Int)
    (hpos : 0 < num) (hden : 0 < den)
    (hexp : exp + (natLog2 num : Int) - (natLog2 den : Int) - 51 ≤ 971)
    (w : F64) (hwc : f64Canonical w = true) (hwf : f64IsFinite w = true) (hwn : f64IsNonNeg w = true)
    (hne : f64Scaled1074 w ≠ f64Scaled1074 (roundRatio false num den exp)) :
    let res := roundRatio false num den exp
    let exN := scale2Num num (exp + 1074)
    let exD := scale2Den den (exp + 1074)
    (f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs ≤
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs ∧
    ((f64Scaled1074 res * (exD : Int) - (exN : Int)).natAbs =
      (f64Scaled1074 w * (exD : Int) - (exN : Int)).natAbs →
      f64IsEvenSig res = true ∧ f64IsEvenSig w = false) := by
  unfold roundRatio at hne ⊢
  have hnum_b : (num == 0) = false := by simp; omega
  have hden_b : (den == 0) = false := by simp; omega
  simp only [hnum_b, hden_b, Bool.false_eq_true, ↓reduceIte] at hne ⊢
  let diff : Int := (natLog2 num : Int) - (natLog2 den : Int)
  let e0 : Int := max (-1074) (exp + diff - 52)
  let s0 : Int := exp - e0
  let num0 := if s0 ≥ 0 then num <<< s0.toNat else num
  let den0 := if s0 ≥ 0 then den else den <<< (-s0).toNat
  have hden_pos0 : 0 < den0 := by
    dsimp only [den0]; split
    · exact hden
    · rw [Nat.shiftLeft_eq]; exact Nat.mul_pos hden (Nat.pow_pos (by decide))
  have hnum_lt : num < 2 ^ (natLog2 num + 1) := lt_pow_succ_natLog2 num
  have hden_ge : 2 ^ natLog2 den ≤ den := pow_natLog2_le den hden
  have hnum_lt0 : num0 < two53 * den0 := by
    dsimp only [num0, den0]
    split
    · next hs =>
      have hs_nat : s0.toNat + natLog2 num + 1 ≤ 53 + natLog2 den := by omega
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat ≤ 2 ^ (53 + natLog2 den) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h1 : num * 2 ^ s0.toNat < 2 ^ (natLog2 num + 1) * 2 ^ s0.toNat :=
        Nat.mul_lt_mul_of_pos_right hnum_lt (Nat.pow_pos (by decide))
      have h2 : two53 * den ≥ 2 ^ 53 * 2 ^ natLog2 den := by
        rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_ge
      have hpow2 : 2 ^ (53 + natLog2 den) = 2 ^ 53 * 2 ^ natLog2 den := Nat.pow_add 2 53 (natLog2 den)
      omega
    · next hs =>
      have hs_neg : (-s0).toNat + natLog2 den + 53 ≥ natLog2 num + 1 := by omega
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ (natLog2 num + 1) ≤ 2 ^ (53 + (natLog2 den + (-s0).toNat)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (53 + (natLog2 den + (-s0).toNat)) =
          2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
        rw [Nat.pow_add, Nat.pow_add]
      have hden_mul : 2 ^ natLog2 den * 2 ^ (-s0).toNat ≤ den * 2 ^ (-s0).toNat :=
        Nat.mul_le_mul_right _ hden_ge
      have hmul_two : two53 * (den * 2 ^ (-s0).toNat) ≥ 2 ^ 53 * (2 ^ natLog2 den * 2 ^ (-s0).toNat) := by
        rw [two53_pow_eq]; exact Nat.mul_le_mul_left _ hden_mul
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hnum_lt hpow) (by rw [hpow2]; exact hmul_two)
  have hnum_ge := pow_natLog2_le num hpos
  have hden_lt := lt_pow_succ_natLog2 den
  have hsub : e0 > -1074 → two52 * den0 ≤ 2 * num0 := by
    intro he0_gt
    have hs0_eq : s0 = 52 - diff := by omega
    dsimp only [num0, den0]; split
    · next hs =>
      have hnat : s0.toNat + natLog2 num = 52 + natLog2 den := by omega
      rw [Nat.shiftLeft_eq]
      have hden2 : two52 * den < 2 ^ 52 * 2 ^ (natLog2 den + 1) := by
        rw [two52_pow_eq]; exact Nat.mul_lt_mul_of_pos_left hden_lt (Nat.pow_pos (by decide))
      have hpow : 2 ^ 52 * 2 ^ (natLog2 den + 1) = 2 * (2 ^ natLog2 num * 2 ^ s0.toNat) := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
        congr 1; omega
      have hnum2 : 2 ^ natLog2 num * 2 ^ s0.toNat ≤ num * 2 ^ s0.toNat :=
        Nat.mul_le_mul_right _ hnum_ge
      omega
    · next hs =>
      have hnat : (-s0).toNat + natLog2 den + 52 = natLog2 num := by omega
      rw [Nat.shiftLeft_eq]
      have hden2 : two52 * (den * 2 ^ (-s0).toNat) < 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) := by
        rw [two52_pow_eq]
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hden_lt (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
      have hpow : 2 ^ 52 * (2 ^ (natLog2 den + 1) * 2 ^ (-s0).toNat) = 2 * 2 ^ natLog2 num := by
        rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_one 2, ← Nat.pow_add]
        congr 1; omega
      omega
  have hid := roundRatio_scaled_identity num den exp
  exact roundStep_nearest e0 num0 den0 (scale2Num num (exp + 1074)) (scale2Den den (exp + 1074))
    hden_pos0 (scale2Den_pos hden _) (Int.le_max_left _ _) (by omega) hnum_lt0 hsub hid w hwc hwf hwn hne

theorem roundRatio_mono (num1 den1 : Nat) (exp1 : Int) (num2 den2 : Nat) (exp2 : Int)
    (hden1 : 0 < den1) (hden2 : 0 < den2)
    (hex1 : exp1 + (natLog2 num1 : Int) - (natLog2 den1 : Int) - 51 ≤ 971)
    (hex2 : exp2 + (natLog2 num2 : Int) - (natLog2 den2 : Int) - 51 ≤ 971)
    (hle : scale2Num num1 (exp1 + 1074) * scale2Den den2 (exp2 + 1074) ≤
           scale2Num num2 (exp2 + 1074) * scale2Den den1 (exp1 + 1074)) :
    f64Le (roundRatio false num1 den1 exp1) (roundRatio false num2 den2 exp2) = true := by
  have he1 := roundRatio_scaled1074_error num1 den1 exp1 hden1 hex1
  have he2 := roundRatio_scaled1074_error num2 den2 exp2 hden2 hex2
  rw [f64Le_iff_scaled1074 _ _ he1.2.2.1 he2.2.2.1 he1.1 he2.1]
  by_cases hbad : f64Scaled1074 (roundRatio false num1 den1 exp1) ≤ f64Scaled1074 (roundRatio false num2 den2 exp2)
  · exact hbad
  · exfalso
    have hlt_sc : f64Scaled1074 (roundRatio false num2 den2 exp2) < f64Scaled1074 (roundRatio false num1 den1 exp1) := by omega
    have hnum1_pos : 0 < num1 := by
      by_cases hz : num1 = 0
      · exfalso
        have hr1 : roundRatio false num1 den1 exp1 = .zero false := by simp [hz, roundRatio]
        rw [hr1, f64Scaled1074] at hlt_sc
        have hnn2 : 0 ≤ f64Scaled1074 (roundRatio false num2 den2 exp2) := by
          cases h2 : roundRatio false num2 den2 exp2 with
          | zero _ => simp [f64Scaled1074]
          | finite neg sig exp =>
            have hnf : neg = false := by simpa [h2, f64IsNonNeg] using he2.2.1
            subst hnf
            simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
            exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2))
          | inf _ => simp [h2, f64IsFinite] at he2
          | nan => simp [h2, f64IsFinite] at he2
        omega
      · omega
    have hnum2_pos : 0 < num2 := by
      by_cases hz : num2 = 0
      · exfalso
        have hex2_z : scale2Num num2 (exp2 + 1074) = 0 := by simp [hz, scale2Num]
        rw [hex2_z, Nat.zero_mul] at hle
        have hhex1_pos : 0 < scale2Num num1 (exp1 + 1074) := by
          unfold scale2Num; split
          · exact Nat.mul_pos hnum1_pos (Nat.pow_pos (by decide))
          · exact hnum1_pos
        have := Nat.mul_pos hhex1_pos (scale2Den_pos hden2 (exp2 + 1074))
        omega
      · omega
    have hn1 := roundRatio_nearest num1 den1 exp1 hnum1_pos hden1 hex1
      (roundRatio false num2 den2 exp2) he2.2.2.1 he2.1 he2.2.1 (by omega)
    have hn2 := roundRatio_nearest num2 den2 exp2 hnum2_pos hden2 hex2
      (roundRatio false num1 den1 exp1) he1.2.2.1 he1.1 he1.2.1 (by omega)
    let z1 := f64Scaled1074 (roundRatio false num1 den1 exp1)
    let z2 := f64Scaled1074 (roundRatio false num2 den2 exp2)
    let N1 : Int := (scale2Num num1 (exp1 + 1074) : Int)
    let D1 : Int := (scale2Den den1 (exp1 + 1074) : Int)
    let N2 : Int := (scale2Num num2 (exp2 + 1074) : Int)
    let D2 : Int := (scale2Den den2 (exp2 + 1074) : Int)
    have hD1_pos : 0 < D1 := Int.natCast_pos.mpr (scale2Den_pos hden1 _)
    have hD2_pos : 0 < D2 := Int.natCast_pos.mpr (scale2Den_pos hden2 _)
    have hadd1 : (z1 + z2) * D1 = z1 * D1 + z2 * D1 := Int.add_mul z1 z2 D1
    have hadd2 : (z1 + z2) * D2 = z1 * D2 + z2 * D2 := Int.add_mul z1 z2 D2
    have hmid1 : (z1 + z2) * D1 ≤ 2 * N1 := by
      have h1 : (z1 * D1 - N1).natAbs ≤ (z2 * D1 - N1).natAbs := hn1.1
      have hdz : z2 * D1 < z1 * D1 := Int.mul_lt_mul_of_pos_right hlt_sc hD1_pos
      omega
    have hmid2 : 2 * N2 ≤ (z1 + z2) * D2 := by
      have h2 : (z2 * D2 - N2).natAbs ≤ (z1 * D2 - N2).natAbs := hn2.1
      have hdz : z2 * D2 < z1 * D2 := Int.mul_lt_mul_of_pos_right hlt_sc hD2_pos
      omega
    have hN_hle : N1 * D2 ≤ N2 * D1 := by
      rw [← Int.natCast_mul, ← Int.natCast_mul]; exact Int.ofNat_le.mpr hle
    have h1D2 : (z1 + z2) * D1 * D2 ≤ 2 * N1 * D2 :=
      Int.mul_le_mul_of_nonneg_right hmid1 (Int.le_of_lt hD2_pos)
    have h2N : 2 * N1 * D2 ≤ 2 * N2 * D1 := by
      rw [Int.mul_assoc 2 N1 D2, Int.mul_assoc 2 N2 D1]
      exact Int.mul_le_mul_of_nonneg_left hN_hle (by omega)
    have h2D1 : 2 * N2 * D1 ≤ (z1 + z2) * D2 * D1 :=
      Int.mul_le_mul_of_nonneg_right hmid2 (Int.le_of_lt hD1_pos)
    have hcomm : (z1 + z2) * D2 * D1 = (z1 + z2) * D1 * D2 := by
      rw [Int.mul_assoc (z1 + z2) D2 D1, Int.mul_comm D2 D1, ← Int.mul_assoc (z1 + z2) D1 D2]
    have hmid1_eq : (z1 + z2) * D1 = 2 * N1 := by
      have heq_mul : (z1 + z2) * D1 * D2 = 2 * N1 * D2 := by omega
      exact Int.eq_of_mul_eq_mul_right (by omega) heq_mul
    have hmid2_eq : 2 * N2 = (z1 + z2) * D2 := by
      have heq_mul : 2 * N2 * D1 = (z1 + z2) * D2 * D1 := by omega
      exact Int.eq_of_mul_eq_mul_right (by omega) heq_mul
    have htie1 : (z1 * D1 - N1).natAbs = (z2 * D1 - N1).natAbs := by omega
    have htie2 : (z2 * D2 - N2).natAbs = (z1 * D2 - N2).natAbs := by omega
    have hev1 := (hn1.2 htie1).1
    have hev2 := (hn2.2 htie2).2
    simp [hev1] at hev2

private theorem f64Scaled1074_nonneg (x : F64) (hnn : f64IsNonNeg x = true) :
    0 ≤ f64Scaled1074 x := by
  cases x with
  | zero _ => simp [f64Scaled1074]
  | finite neg sig exp =>
    have hnf : neg = false := by simpa [f64IsNonNeg] using hnn
    subst hnf
    simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
    exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2))
  | inf _ => simp [f64Scaled1074]
  | nan => simp [f64Scaled1074]

theorem f64Zero_canonical : f64Canonical f64Zero = true := by decide

theorem f64One_canonical : f64Canonical f64One = true := by decide

theorem f64One_scaled1074 : f64Scaled1074 f64One = (2 : Int) ^ 1074 := by
  simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
  rw [two52_pow_eq, Int.natCast_pow]
  change (2 : Int) ^ 52 * (2 : Int) ^ (-52 + 1074).toNat = (2 : Int) ^ 1074
  rw [← Int.pow_add]
  rfl

private theorem roundFinalize_neg (q3 : Nat) (e3 : Int) :
    roundFinalize true q3 e3 = f64Neg (roundFinalize false q3 e3) := by
  unfold roundFinalize
  split
  · simp [f64Neg]
  · split
    · simp [f64Neg]
    · split <;> simp [f64Neg]

private theorem roundFinish_neg (e1 : Int) (q1 r1 den0 : Nat) :
    roundFinish true e1 q1 r1 den0 = f64Neg (roundFinish false e1 q1 r1 den0) := by
  unfold roundFinish
  dsimp only
  exact roundFinalize_neg _ _

private theorem roundStep_neg (e0 : Int) (num0 den0 : Nat) :
    roundStep true e0 num0 den0 = f64Neg (roundStep false e0 num0 den0) := by
  unfold roundStep
  dsimp only
  split <;> exact roundFinish_neg _ _ _ _

theorem roundRatio_neg (num den : Nat) (exp : Int) :
    roundRatio true num den exp = f64Neg (roundRatio false num den exp) := by
  unfold roundRatio
  split
  · simp [f64Neg]
  · split
    · simp [f64Neg]
    · exact roundStep_neg _ _ _

theorem f64Neg_scaled1074 (x : F64) :
    f64Scaled1074 (f64Neg x) = -f64Scaled1074 x := by
  cases x with
  | zero neg => cases neg <;> simp [f64Neg, f64Scaled1074]
  | finite neg sig exp => cases neg <;> simp [f64Neg, f64Scaled1074, Int.neg_mul]
  | inf neg => cases neg <;> simp [f64Neg, f64Scaled1074]
  | nan => simp [f64Neg, f64Scaled1074]

theorem f64Neg_isFinite (x : F64) :
    f64IsFinite (f64Neg x) = f64IsFinite x := by
  cases x <;> rfl

theorem f64OfNat_scaled1074 (n : Nat) (hn : n < two53) :
    f64Scaled1074 (f64OfNat n) = (n : Int) * (2 : Int) ^ 1074 := by
  by_cases hz : n = 0
  · subst hz
    have h0 : f64OfNat 0 = f64Zero := rfl
    rw [h0, Int.natCast_zero, Int.zero_mul]
    rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero hz
    have heq0 : f64OfNat n = roundRatio false n 1 0 := by
      simp [f64OfNat, f64OfInt, hz]
      have hlt : ¬((n : Int) < 0) := by omega
      simp [hlt]
    rw [heq0]
    have hlog : natLog2 n ≤ 52 := by
      by_cases hl : 53 ≤ natLog2 n
      · exfalso
        have h1 := pow_natLog2_le n hpos
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        rw [← two53_pow_eq] at h2
        omega
      · omega
    have hexp : (0 : Int) + (natLog2 n : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by
      have h1 : natLog2 1 = 0 := by decide
      rw [h1]; omega
    have herr := roundRatio_scaled1074_error n 1 0 (by decide) hexp
    let sigW := n * 2 ^ (52 - natLog2 n)
    let expW : Int := (natLog2 n : Int) - 52
    let w : F64 := .finite false sigW expW
    have hsig_lo : two52 ≤ sigW := by
      have h1 := pow_natLog2_le n hpos
      have h2 := Nat.mul_le_mul_right (2 ^ (52 - natLog2 n)) h1
      rw [← Nat.pow_add, Nat.add_sub_of_le hlog, ← two52_pow_eq] at h2
      exact h2
    have hsig_hi : sigW < two53 := by
      have h1 := lt_pow_succ_natLog2 n
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (52 - natLog2 n))
      have hexp53 : natLog2 n + 1 + (52 - natLog2 n) = 53 := by omega
      rw [← Nat.pow_add, hexp53, ← two53_pow_eq] at h2
      exact h2
    have hwc : f64Canonical w = true := by
      simp only [w, f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      left; exact ⟨⟨⟨hsig_lo, hsig_hi⟩, by omega⟩, by omega⟩
    have hwf : f64IsFinite w = true := rfl
    have hwn : f64IsNonNeg w = true := rfl
    have hw_sc : f64Scaled1074 w = (n : Int) * (2 : Int) ^ 1074 := by
      simp only [w, f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
      dsimp only [sigW, expW]
      rw [Int.natCast_mul, Int.natCast_pow, Int.mul_assoc]
      have he52 : (52 - natLog2 n) + ((natLog2 n : Int) - 52 + 1074).toNat = 1074 := by omega
      change (n : Int) * ((2 : Int) ^ (52 - natLog2 n) * (2 : Int) ^ ((natLog2 n : Int) - 52 + 1074).toNat) = (n : Int) * (2 : Int) ^ 1074
      rw [← Int.pow_add, he52]
    by_cases hne : f64Scaled1074 (roundRatio false n 1 0) = (n : Int) * (2 : Int) ^ 1074
    · exact hne
    · exfalso
      have hn_res := roundRatio_nearest n 1 0 hpos (by decide) hexp w hwc hwf hwn (by rw [hw_sc]; exact fun h => hne h.symm)
      dsimp only at hn_res
      have hsc_num : scale2Num n (0 + 1074) = n * 2 ^ (0 + 1074 : Int).toNat := by
        unfold scale2Num
        have hge : (0 + 1074 : Int) ≥ 0 := by omega
        simp only [hge, ↓reduceIte]
      have hsc_den : scale2Den 1 (0 + 1074) = 1 := by
        unfold scale2Den
        have hge : (0 + 1074 : Int) ≥ 0 := by omega
        simp only [hge, ↓reduceIte]
      have h_pow_int : ((n * 2 ^ (0 + 1074 : Int).toNat : Nat) : Int) = (n : Int) * (2 : Int) ^ 1074 := by
        rw [Int.natCast_mul, Int.natCast_pow, show (0 + 1074 : Int).toNat = 1074 by omega]
        rfl
      have hle_abs := hn_res.1
      rw [hsc_num, hsc_den, Int.natCast_one, Int.mul_one, Int.mul_one, h_pow_int, hw_sc, Int.sub_self, Int.natAbs_zero] at hle_abs
      have hdiff0 : f64Scaled1074 (roundRatio false n 1 0) - (n : Int) * (2 : Int) ^ 1074 = 0 :=
        Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle_abs)
      exact hne (Int.eq_of_sub_eq_zero hdiff0)

theorem f64OfNat_finite_nonneg (n : Nat) (hn : n < two53) :
    f64IsFinite (f64OfNat n) = true ∧ f64IsNonNeg (f64OfNat n) = true := by
  by_cases hz : n = 0
  · subst hz; exact ⟨rfl, rfl⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hz
    have heq0 : f64OfNat n = roundRatio false n 1 0 := by
      simp [f64OfNat, f64OfInt, hz]
      have hlt : ¬((n : Int) < 0) := by omega
      simp [hlt]
    rw [heq0]
    have hlog : natLog2 n ≤ 52 := by
      by_cases hl : 53 ≤ natLog2 n
      · exfalso
        have h1 := pow_natLog2_le n hpos
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        rw [← two53_pow_eq] at h2
        omega
      · omega
    have hexp : (0 : Int) + (natLog2 n : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by
      have h1 : natLog2 1 = 0 := by decide
      rw [h1]; omega
    have herr := roundRatio_scaled1074_error n 1 0 (by decide) hexp
    exact ⟨herr.1, herr.2.1⟩

theorem f64OfInt_scaled1074 (i : Int) (hi : i.natAbs < two53) :
    f64Scaled1074 (f64OfInt i) = i * (2 : Int) ^ 1074 := by
  by_cases hneg : i < 0
  · have hnz : (i == 0) = false := by simp; omega
    have hneg_t : (i < 0) = true := by simp [hneg]
    have hnz_n : (i.natAbs : Int) ≠ 0 := by omega
    have hbeq_n : ((i.natAbs : Int) == 0) = false := beq_false_of_ne hnz_n
    have hlt_n : decide ((i.natAbs : Int) < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    have hof1 : f64OfInt i = roundRatio true i.natAbs 1 0 := by simp [f64OfInt, hnz, hneg_t]
    have hof2 : f64OfNat i.natAbs = roundRatio false i.natAbs 1 0 := by
      unfold f64OfNat f64OfInt
      simp [hbeq_n, hlt_n]
    rw [hof1, roundRatio_neg, ← hof2, f64Neg_scaled1074, f64OfNat_scaled1074 i.natAbs hi]
    have hie : -(i.natAbs : Int) = i := by omega
    rw [← Int.neg_mul, hie]
  · have hof : f64OfInt i = f64OfNat i.toNat := by
      simp [f64OfNat, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
    rw [hof, f64OfNat_scaled1074 i.toNat (by omega)]
    have hie : (i.toNat : Int) = i := Int.toNat_of_nonneg (by omega)
    rw [hie]

theorem f64OfInt_finite_lt53 (i : Int) (hi : i.natAbs < two53) :
    f64IsFinite (f64OfInt i) = true := by
  by_cases hneg : i < 0
  · have hnz : (i == 0) = false := by simp; omega
    have hneg_t : (i < 0) = true := by simp [hneg]
    have hnz_n : (i.natAbs : Int) ≠ 0 := by omega
    have hbeq_n : ((i.natAbs : Int) == 0) = false := beq_false_of_ne hnz_n
    have hlt_n : decide ((i.natAbs : Int) < 0) = false := decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    have hof1 : f64OfInt i = roundRatio true i.natAbs 1 0 := by simp [f64OfInt, hnz, hneg_t]
    have hof2 : f64OfNat i.natAbs = roundRatio false i.natAbs 1 0 := by
      unfold f64OfNat f64OfInt
      simp [hbeq_n, hlt_n]
    rw [hof1, roundRatio_neg, ← hof2, f64Neg_isFinite]
    exact (f64OfNat_finite_nonneg i.natAbs hi).1
  · have hof : f64OfInt i = f64OfNat i.toNat := by
      simp [f64OfNat, Int.toNat_of_nonneg (by omega : 0 ≤ i)]
    rw [hof]
    exact (f64OfNat_finite_nonneg i.toNat (by omega)).1

theorem f64OfInt_mono (a b : Int) (ha : a.natAbs < two53) (hb : b.natAbs < two53) (hle : a ≤ b) :
    f64Le (f64OfInt a) (f64OfInt b) = true := by
  rw [f64Le_iff_scaled1074 _ _ (f64OfInt_canonical a) (f64OfInt_canonical b)
    (f64OfInt_finite_lt53 a ha) (f64OfInt_finite_lt53 b hb)]
  rw [f64OfInt_scaled1074 a ha, f64OfInt_scaled1074 b hb]
  exact Int.mul_le_mul_of_nonneg_right hle (Int.pow_nonneg (by omega : (0 : Int) ≤ 2))

theorem f64Min_zero_one_props (x : F64)
    (hx : f64Canonical x = true) (hxf : f64IsFinite x = true) :
    f64Canonical (f64Min x f64One) = true ∧
    f64IsFinite (f64Min x f64One) = true ∧
    f64Scaled1074 (f64Min x f64One) = min (f64Scaled1074 x) ((2 : Int) ^ 1074) := by
  have hz1 : ∀ neg : Bool, f64Min (.zero neg) f64One = .zero neg := by
    intro neg; cases neg <;> decide
  have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
  cases x with
  | zero neg =>
    rw [hz1 neg]
    refine ⟨by cases neg <;> decide, rfl, ?_⟩
    simp only [f64Scaled1074]
    exact (Int.min_eq_left hp1074).symm
  | finite neg sx ex =>
    change f64Canonical (if f64Le (.finite neg sx ex) f64One then .finite neg sx ex else f64One) = true ∧
      f64IsFinite (if f64Le (.finite neg sx ex) f64One then .finite neg sx ex else f64One) = true ∧
      f64Scaled1074 (if f64Le (.finite neg sx ex) f64One then .finite neg sx ex else f64One) =
        min (f64Scaled1074 (.finite neg sx ex)) ((2 : Int) ^ 1074)
    by_cases hle : f64Le (.finite neg sx ex) f64One = true
    · simp only [hle, ↓reduceIte]
      have hsc : f64Scaled1074 (.finite neg sx ex) ≤ (2 : Int) ^ 1074 := by
        rw [← f64One_scaled1074]
        exact (f64Le_iff_scaled1074 _ _ hx f64One_canonical hxf rfl).mp hle
      exact ⟨hx, hxf, (Int.min_eq_left hsc).symm⟩
    · have hf : f64Le (.finite neg sx ex) f64One = false := by
        cases h : f64Le (.finite neg sx ex) f64One with
        | true => exact absurd h hle
        | false => rfl
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hsc : (2 : Int) ^ 1074 ≤ f64Scaled1074 (.finite neg sx ex) := by
        by_cases hc : (2 : Int) ^ 1074 ≤ f64Scaled1074 (.finite neg sx ex)
        · exact hc
        · exfalso; apply hle
          rw [f64Le_iff_scaled1074 _ _ hx f64One_canonical hxf rfl, f64One_scaled1074]
          generalize (2 : Int) ^ 1074 = P at hc ⊢
          omega
      exact ⟨f64One_canonical, rfl, by rw [f64One_scaled1074]; exact (Int.min_eq_right hsc).symm⟩
  | inf _ => simp [f64IsFinite] at hxf
  | nan => simp [f64IsFinite] at hxf

theorem f64Clamp_zero_one_scaled1074 (x : F64)
    (hx : f64Canonical x = true) (hxf : f64IsFinite x = true) :
    f64Scaled1074 (f64Clamp x f64Zero f64One) = min (max (f64Scaled1074 x) 0) ((2 : Int) ^ 1074) := by
  have ⟨hyc, hyf, hysc⟩ := f64Min_zero_one_props x hx hxf
  unfold f64Clamp
  have hmax : f64Scaled1074 (f64Max f64Zero (f64Min x f64One)) = max (f64Scaled1074 (f64Min x f64One)) 0 := by
    cases hy_eq : f64Min x f64One with
    | zero neg =>
      have hm0 : f64Max f64Zero (.zero neg) = if f64Le f64Zero (.zero neg) then .zero neg else f64Zero := by
        simp [f64Max, f64Zero]
      rw [hm0]
      split <;> simp [f64Zero, f64Scaled1074]
    | finite neg sy ey =>
      rw [hy_eq] at hyc hyf
      change f64Scaled1074 (if f64Le f64Zero (.finite neg sy ey) then .finite neg sy ey else f64Zero) =
        max (f64Scaled1074 (.finite neg sy ey)) 0
      by_cases hle : f64Le f64Zero (.finite neg sy ey) = true
      · simp only [hle, ↓reduceIte]
        have hsc : 0 ≤ f64Scaled1074 (.finite neg sy ey) := by
          have := (f64Le_iff_scaled1074 f64Zero (.finite neg sy ey) f64Zero_canonical hyc rfl hyf).mp hle
          simpa [f64Zero, f64Scaled1074] using this
        exact (Int.max_eq_left hsc).symm
      · have hf : f64Le f64Zero (.finite neg sy ey) = false := by
          cases h : f64Le f64Zero (.finite neg sy ey) with
          | true => exact absurd h hle
          | false => rfl
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hsc : f64Scaled1074 (.finite neg sy ey) ≤ 0 := by
          by_cases hc : f64Scaled1074 (.finite neg sy ey) ≤ 0
          · exact hc
          · exfalso; apply hle
            rw [f64Le_iff_scaled1074 f64Zero (.finite neg sy ey) f64Zero_canonical hyc rfl hyf]
            simp only [f64Zero, f64Scaled1074] at hc ⊢
            omega
        simp only [f64Zero, f64Scaled1074]
        exact (Int.max_eq_right hsc).symm
    | inf _ => rw [hy_eq] at hyf; simp [f64IsFinite] at hyf
    | nan => rw [hy_eq] at hyf; simp [f64IsFinite] at hyf
  rw [hmax, hysc]
  have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
  generalize (2 : Int) ^ 1074 = P at hp1074 ⊢
  omega

theorem f64Clamp_zero_one_mono (x y : F64)
    (hx : f64Canonical x = true) (hy : f64Canonical y = true)
    (hxf : f64IsFinite x = true) (hyf : f64IsFinite y = true)
    (hle : f64Le x y = true) :
    f64Le (f64Clamp x f64Zero f64One) (f64Clamp y f64Zero f64One) = true := by
  have hc1 := f64Clamp_canonical x f64Zero f64One hx f64Zero_canonical f64One_canonical
  have hc2 := f64Clamp_canonical y f64Zero f64One hy f64Zero_canonical f64One_canonical
  have hf1 := f64Clamp_zero_one_finite x
  have hf2 := f64Clamp_zero_one_finite y
  rw [f64Le_iff_scaled1074 _ _ hc1 hc2 hf1 hf2]
  rw [f64Clamp_zero_one_scaled1074 x hx hxf, f64Clamp_zero_one_scaled1074 y hy hyf]
  have hsc := (f64Le_iff_scaled1074 x y hx hy hxf hyf).mp hle
  generalize (2 : Int) ^ 1074 = P
  omega

private theorem mul4_shuffle (a b c d : Nat) :
    a * b * (c * d) = a * c * (b * d) := by
  rw [Nat.mul_assoc a b (c * d), Nat.mul_left_comm b c d, ← Nat.mul_assoc a c (b * d)]

private theorem mul5_shuffle (a b c d e : Nat) :
    a * (b * (c * d * e)) = a * c * (b * d) * (1 * e) := by
  rw [Nat.one_mul, ← Nat.mul_assoc a b, ← Nat.mul_assoc (a * b) (c * d) e, mul4_shuffle a b c d]

private theorem scale2_div_identity_aux (sa sb K : Nat) (ea eb : Int)
    (hea : -(K : Int) ≤ ea) (heb : -(K : Int) ≤ eb) :
    scale2Num sa (ea - eb + (K : Int)) * (sb * 2 ^ (eb + (K : Int)).toNat) =
      (sa * 2 ^ (ea + (K : Int)).toNat) * 2 ^ K * scale2Den sb (ea - eb + (K : Int)) := by
  unfold scale2Num scale2Den
  by_cases hge : ea - eb + (K : Int) ≥ 0
  · simp only [hge, ↓reduceIte]
    have hpow : (ea - eb + (K : Int)).toNat + (eb + (K : Int)).toNat = (ea + (K : Int)).toNat + K := by omega
    rw [mul4_shuffle sa (2 ^ (ea - eb + (K : Int)).toNat) sb (2 ^ (eb + (K : Int)).toNat), ← Nat.pow_add, hpow, Nat.pow_add]
    rw [Nat.mul_comm (2 ^ (ea + (K : Int)).toNat) (2 ^ K), mul4_shuffle sa sb (2 ^ K) (2 ^ (ea + (K : Int)).toNat)]
    rw [Nat.mul_comm sb (2 ^ (ea + (K : Int)).toNat), ← Nat.mul_assoc, Nat.mul_right_comm sa (2 ^ K)]
  · simp only [hge, ↓reduceIte]
    have hpow : (eb + (K : Int)).toNat = (ea + (K : Int)).toNat + K + (-(ea - eb + (K : Int))).toNat := by omega
    rw [← Nat.mul_assoc sa sb, hpow, Nat.pow_add, Nat.pow_add, mul4_shuffle sa sb _ _]
    rw [← Nat.mul_assoc sa]

private theorem div_cross_of_scaled_le (sa1 sb sa2 K : Nat) (ea1 ea2 eb : Int)
    (hsb_pos : 0 < sb) (hcan1 : -(K : Int) ≤ ea1) (hcan2 : -(K : Int) ≤ ea2) (hcanb : -(K : Int) ≤ eb)
    (hsc_le : sa1 * 2 ^ (ea1 + (K : Int)).toNat ≤ sa2 * 2 ^ (ea2 + (K : Int)).toNat) :
    scale2Num sa1 (ea1 - eb + (K : Int)) * scale2Den sb (ea2 - eb + (K : Int)) ≤
      scale2Num sa2 (ea2 - eb + (K : Int)) * scale2Den sb (ea1 - eb + (K : Int)) := by
  have hid1 := scale2_div_identity_aux sa1 sb K ea1 eb hcan1 hcanb
  have hid2 := scale2_div_identity_aux sa2 sb K ea2 eb hcan2 hcanb
  have hdenb_pos : 0 < sb * 2 ^ (eb + (K : Int)).toNat := Nat.mul_pos hsb_pos (Nat.pow_pos (by decide : 0 < 2))
  apply Nat.le_of_mul_le_mul_right _ hdenb_pos
  calc scale2Num sa1 (ea1 - eb + (K : Int)) * scale2Den sb (ea2 - eb + (K : Int)) * (sb * 2 ^ (eb + (K : Int)).toNat)
      = (scale2Num sa1 (ea1 - eb + (K : Int)) * (sb * 2 ^ (eb + (K : Int)).toNat)) * scale2Den sb (ea2 - eb + (K : Int)) :=
          Nat.mul_right_comm _ _ _
    _ = (sa1 * 2 ^ (ea1 + (K : Int)).toNat) * (2 ^ K * scale2Den sb (ea1 - eb + (K : Int))) * scale2Den sb (ea2 - eb + (K : Int)) := by
          rw [hid1, Nat.mul_assoc (sa1 * 2 ^ (ea1 + (K : Int)).toNat)]
    _ = (sa1 * 2 ^ (ea1 + (K : Int)).toNat) * ((2 ^ K * scale2Den sb (ea1 - eb + (K : Int))) * scale2Den sb (ea2 - eb + (K : Int))) :=
          Nat.mul_assoc _ _ _
    _ ≤ (sa2 * 2 ^ (ea2 + (K : Int)).toNat) * ((2 ^ K * scale2Den sb (ea1 - eb + (K : Int))) * scale2Den sb (ea2 - eb + (K : Int))) :=
          Nat.mul_le_mul_right _ hsc_le
    _ = (sa2 * 2 ^ (ea2 + (K : Int)).toNat) * (2 ^ K * scale2Den sb (ea2 - eb + (K : Int))) * scale2Den sb (ea1 - eb + (K : Int)) := by
          rw [Nat.mul_right_comm (2 ^ K) (scale2Den sb (ea1 - eb + (K : Int))) (scale2Den sb (ea2 - eb + (K : Int))),
              ← Nat.mul_assoc (sa2 * 2 ^ (ea2 + (K : Int)).toNat)]
    _ = (scale2Num sa2 (ea2 - eb + (K : Int)) * (sb * 2 ^ (eb + (K : Int)).toNat)) * scale2Den sb (ea1 - eb + (K : Int)) := by
          rw [← Nat.mul_assoc (sa2 * 2 ^ (ea2 + (K : Int)).toNat) (2 ^ K), ← hid2]
    _ = scale2Num sa2 (ea2 - eb + (K : Int)) * scale2Den sb (ea1 - eb + (K : Int)) * (sb * 2 ^ (eb + (K : Int)).toNat) :=
          (Nat.mul_right_comm _ _ _).symm

theorem f64Div_nonneg_mono (a1 a2 b : F64)
    (ha1 : f64Canonical a1 = true) (ha2 : f64Canonical a2 = true) (hb : f64Canonical b = true)
    (he1 : f64ExpLe 500 a1 = true) (he2 : f64ExpLe 500 a2 = true)
    (hn1 : f64IsNonNeg a1 = true) (hn2 : f64IsNonNeg a2 = true)
    (sb : Nat) (eb : Int) (hb_eq : b = .finite false sb eb) (hsb : two52 ≤ sb) (heb_lo : -100 ≤ eb) (heb_hi : eb ≤ 500)
    (hle : f64Le a1 a2 = true) :
    f64Le (f64Div a1 b) (f64Div a2 b) = true := by
  subst hb_eq
  have ha1f : f64IsFinite a1 = true := f64ExpLe_isFinite he1
  have ha2f : f64IsFinite a2 = true := f64ExpLe_isFinite he2
  have hlogb : 52 ≤ natLog2 sb := by
    by_cases hl : natLog2 sb < 52
    · exfalso
      have := lt_pow_succ_natLog2 sb
      have hpow : 2 ^ (natLog2 sb + 1) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      rw [← two52_pow_eq] at hpow
      omega
    · omega
  cases a1 with
  | zero na1 =>
    have hres1 : f64Div (.zero na1) (.finite false sb eb) = .zero (na1 != false) := rfl
    rw [hres1]
    cases a2 with
    | zero na2 =>
      rw [show f64Div (.zero na2) (.finite false sb eb) = .zero (na2 != false) from rfl]
      cases na1 <;> cases na2 <;> decide
    | finite na2 sa2 ea2 =>
      have hna2 : na2 = false := by simpa [f64IsNonNeg] using hn2
      subst hna2
      have hres2 : f64Div (.finite false sa2 ea2) (.finite false sb eb) = roundRatio false sa2 sb (ea2 - eb) := rfl
      rw [hres2]
      have he2' : 0 < sa2 ∧ sa2 < two53 ∧ ea2 ≤ 500 := by simpa [f64ExpLe] using he2
      have hlog2 : natLog2 sa2 ≤ 52 := by
        by_cases hl : 53 ≤ natLog2 sa2
        · exfalso
          have := pow_natLog2_le sa2 he2'.1
          have hpow : 2 ^ 53 ≤ 2 ^ natLog2 sa2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          rw [← two53_pow_eq] at hpow
          omega
        · omega
      have hcan2' : -1074 ≤ ea2 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha2
        omega
      have hex2 : (ea2 - eb) + (natLog2 sa2 : Int) - (natLog2 sb : Int) - 51 ≤ 971 := by omega
      have hsb_pos : 0 < sb := by
        have h252 : 0 < two52 := by decide
        omega
      have herr2 := roundRatio_scaled1074_error sa2 sb (ea2 - eb) hsb_pos hex2
      have hc1 : f64Canonical (.zero (na1 != false)) = true := by cases na1 <;> decide
      have hf1 : f64IsFinite (.zero (na1 != false)) = true := by cases na1 <;> rfl
      rw [f64Le_iff_scaled1074 _ _ hc1 herr2.2.2.1 hf1 herr2.1]
      simp only [f64Scaled1074]
      exact f64Scaled1074_nonneg _ herr2.2.1
    | inf _ => simp [f64IsFinite] at ha2f
    | nan => simp [f64IsFinite] at ha2f
  | finite na1 sa1 ea1 =>
    have hna1 : na1 = false := by simpa [f64IsNonNeg] using hn1
    subst hna1
    cases a2 with
    | zero na2 =>
      exfalso
      have hsc := (f64Le_iff_scaled1074 _ _ ha1 ha2 ha1f ha2f).mp hle
      have hpos := f64Scaled1074_pos_of_nonneg_finite ha1
      rw [show f64Scaled1074 (.zero na2) = 0 from rfl] at hsc
      omega
    | finite na2 sa2 ea2 =>
      have hna2 : na2 = false := by simpa [f64IsNonNeg] using hn2
      subst hna2
      change f64Le (roundRatio false sa1 sb (ea1 - eb)) (roundRatio false sa2 sb (ea2 - eb)) = true
      have he1' : 0 < sa1 ∧ sa1 < two53 ∧ ea1 ≤ 500 := by simpa [f64ExpLe] using he1
      have he2' : 0 < sa2 ∧ sa2 < two53 ∧ ea2 ≤ 500 := by simpa [f64ExpLe] using he2
      have hcan1' : -1074 ≤ ea1 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha1
        omega
      have hcan2' : -1074 ≤ ea2 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha2
        omega
      have hlog1 : natLog2 sa1 ≤ 52 := by
        by_cases hl : 53 ≤ natLog2 sa1
        · exfalso; have := pow_natLog2_le sa1 he1'.1
          have hpow : 2 ^ 53 ≤ 2 ^ natLog2 sa1 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          rw [← two53_pow_eq] at hpow; omega
        · omega
      have hlog2 : natLog2 sa2 ≤ 52 := by
        by_cases hl : 53 ≤ natLog2 sa2
        · exfalso; have := pow_natLog2_le sa2 he2'.1
          have hpow : 2 ^ 53 ≤ 2 ^ natLog2 sa2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          rw [← two53_pow_eq] at hpow; omega
        · omega
      have hex1 : (ea1 - eb) + (natLog2 sa1 : Int) - (natLog2 sb : Int) - 51 ≤ 971 := by omega
      have hex2 : (ea2 - eb) + (natLog2 sa2 : Int) - (natLog2 sb : Int) - 51 ≤ 971 := by omega
      have hsb_pos : 0 < sb := by
        have h252 : 0 < two52 := by decide
        omega
      have hsc_le : sa1 * 2 ^ (ea1 + 1074).toNat ≤ sa2 * 2 ^ (ea2 + 1074).toNat := by
        have hsc := (f64Le_iff_scaled1074 _ _ ha1 ha2 ha1f ha2f).mp hle
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hsc
        have hsc_nat : ((sa1 * 2 ^ (ea1 + 1074).toNat : Nat) : Int) ≤ ((sa2 * 2 ^ (ea2 + 1074).toNat : Nat) : Int) := by
          simpa [Int.natCast_mul, Int.natCast_pow] using hsc
        exact Int.ofNat_le.mp hsc_nat
      have hcross : scale2Num sa1 (ea1 - eb + 1074) * scale2Den sb (ea2 - eb + 1074) ≤
          scale2Num sa2 (ea2 - eb + 1074) * scale2Den sb (ea1 - eb + 1074) :=
        div_cross_of_scaled_le sa1 sb sa2 1074 ea1 ea2 eb hsb_pos hcan1' hcan2' (by omega) hsc_le
      exact roundRatio_mono sa1 sb (ea1 - eb) sa2 sb (ea2 - eb) hsb_pos hsb_pos hex1 hex2 hcross
    | inf _ => simp [f64IsFinite] at ha2f
    | nan => simp [f64IsFinite] at ha2f
  | inf _ => simp [f64IsFinite] at ha1f
  | nan => simp [f64IsFinite] at ha1f

theorem f64Div_nonpos_left (a b : F64)
    (ha : f64Canonical a = true) (hea : f64ExpLe 500 a = true) (hnonpos : f64Scaled1074 a ≤ 0)
    (sb : Nat) (eb : Int) (hb_eq : b = .finite false sb eb) (hsb : two52 ≤ sb) (heb_lo : -100 ≤ eb) :
    f64IsFinite (f64Div a b) = true ∧ f64Scaled1074 (f64Div a b) ≤ 0 := by
  subst hb_eq
  have hlogb : 52 ≤ natLog2 sb := by
    by_cases hl : natLog2 sb < 52
    · exfalso; have := lt_pow_succ_natLog2 sb
      have hpow : 2 ^ (natLog2 sb + 1) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      rw [← two52_pow_eq] at hpow; omega
    · omega
  have hsb_pos : 0 < sb := by
    have h252 : 0 < two52 := by decide
    omega
  cases a with
  | zero na =>
    change f64IsFinite (.zero (na != false)) = true ∧ f64Scaled1074 (.zero (na != false)) ≤ 0
    cases na <;> simp [f64IsFinite, f64Scaled1074]
  | finite na sa ea =>
    by_cases hna : na = false
    · exfalso; subst hna
      have hpos := f64Scaled1074_pos_of_nonneg_finite ha
      omega
    · have hna_t : na = true := by cases na <;> simp_all
      subst hna_t
      change f64IsFinite (roundRatio true sa sb (ea - eb)) = true ∧ f64Scaled1074 (roundRatio true sa sb (ea - eb)) ≤ 0
      rw [roundRatio_neg, f64Neg_isFinite, f64Neg_scaled1074]
      have hea' : 0 < sa ∧ sa < two53 ∧ ea ≤ 500 := by simpa [f64ExpLe] using hea
      have hloga : natLog2 sa ≤ 52 := by
        by_cases hl : 53 ≤ natLog2 sa
        · exfalso; have := pow_natLog2_le sa hea'.1
          have hpow : 2 ^ 53 ≤ 2 ^ natLog2 sa := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          rw [← two53_pow_eq] at hpow; omega
        · omega
      have hex_ab : (ea - eb) + (natLog2 sa : Int) - (natLog2 sb : Int) - 51 ≤ 971 := by omega
      have herr := roundRatio_scaled1074_error sa sb (ea - eb) hsb_pos hex_ab
      have hnn := f64Scaled1074_nonneg _ herr.2.1
      exact ⟨herr.1, by omega⟩
  | inf _ => simp [f64ExpLe] at hea
  | nan => simp [f64ExpLe] at hea

private theorem scale2_mul_identity_aux (sa sb K : Nat) (ea eb : Int)
    (hea : -(K : Int) ≤ ea) (heb : -(K : Int) ≤ eb) :
    scale2Num (sa * sb) (ea + eb + (K : Int)) * 2 ^ K =
      (sa * 2 ^ (ea + (K : Int)).toNat) * (sb * 2 ^ (eb + (K : Int)).toNat) * scale2Den 1 (ea + eb + (K : Int)) := by
  unfold scale2Num scale2Den
  by_cases hge : ea + eb + (K : Int) ≥ 0
  · simp only [hge, ↓reduceIte]
    have hpow : (ea + eb + (K : Int)).toNat + K = (ea + (K : Int)).toNat + (eb + (K : Int)).toNat := by omega
    rw [Nat.mul_assoc, ← Nat.pow_add, hpow, Nat.pow_add, Nat.mul_one]
    exact mul4_shuffle sa sb (2 ^ (ea + (K : Int)).toNat) (2 ^ (eb + (K : Int)).toNat)
  · simp only [hge, ↓reduceIte]
    have hpow : K = (ea + (K : Int)).toNat + (eb + (K : Int)).toNat + (-(ea + eb + (K : Int))).toNat := by omega
    have hpk : 2 ^ K = 2 ^ (ea + (K : Int)).toNat * 2 ^ (eb + (K : Int)).toNat * 2 ^ (-(ea + eb + (K : Int))).toNat := by
      have h0 := congrArg (2 ^ ·) hpow
      rw [Nat.pow_add, Nat.pow_add] at h0
      exact h0
    rw [hpk, Nat.mul_assoc sa sb]
    exact mul5_shuffle sa sb (2 ^ (ea + (K : Int)).toNat) (2 ^ (eb + (K : Int)).toNat) (2 ^ (-(ea + eb + (K : Int))).toNat)

private theorem mul_cross_of_scaled_le (sa1 sb1 sa2 sb2 K : Nat) (ea1 eb1 ea2 eb2 : Int)
    (hcan_a1 : -(K : Int) ≤ ea1) (hcan_a2 : -(K : Int) ≤ ea2)
    (hcan_b1 : -(K : Int) ≤ eb1) (hcan_b2 : -(K : Int) ≤ eb2)
    (hmul_sc : (sa1 * 2 ^ (ea1 + (K : Int)).toNat) * (sb1 * 2 ^ (eb1 + (K : Int)).toNat) ≤
      (sa2 * 2 ^ (ea2 + (K : Int)).toNat) * (sb2 * 2 ^ (eb2 + (K : Int)).toNat)) :
    scale2Num (sa1 * sb1) (ea1 + eb1 + (K : Int)) * scale2Den 1 (ea2 + eb2 + (K : Int)) ≤
      scale2Num (sa2 * sb2) (ea2 + eb2 + (K : Int)) * scale2Den 1 (ea1 + eb1 + (K : Int)) := by
  have hid1 := scale2_mul_identity_aux sa1 sb1 K ea1 eb1 hcan_a1 hcan_b1
  have hid2 := scale2_mul_identity_aux sa2 sb2 K ea2 eb2 hcan_a2 hcan_b2
  have hpK : 0 < 2 ^ K := Nat.pow_pos (by decide : 0 < 2)
  apply Nat.le_of_mul_le_mul_right _ hpK
  calc scale2Num (sa1 * sb1) (ea1 + eb1 + (K : Int)) * scale2Den 1 (ea2 + eb2 + (K : Int)) * 2 ^ K
      = (scale2Num (sa1 * sb1) (ea1 + eb1 + (K : Int)) * 2 ^ K) * scale2Den 1 (ea2 + eb2 + (K : Int)) :=
          Nat.mul_right_comm _ _ _
    _ = (sa1 * 2 ^ (ea1 + (K : Int)).toNat) * (sb1 * 2 ^ (eb1 + (K : Int)).toNat) *
          (scale2Den 1 (ea1 + eb1 + (K : Int)) * scale2Den 1 (ea2 + eb2 + (K : Int))) := by
          rw [hid1, Nat.mul_assoc]
    _ ≤ (sa2 * 2 ^ (ea2 + (K : Int)).toNat) * (sb2 * 2 ^ (eb2 + (K : Int)).toNat) *
          (scale2Den 1 (ea1 + eb1 + (K : Int)) * scale2Den 1 (ea2 + eb2 + (K : Int))) :=
          Nat.mul_le_mul_right _ hmul_sc
    _ = (sa2 * 2 ^ (ea2 + (K : Int)).toNat) * (sb2 * 2 ^ (eb2 + (K : Int)).toNat) *
          scale2Den 1 (ea2 + eb2 + (K : Int)) * scale2Den 1 (ea1 + eb1 + (K : Int)) := by
          rw [Nat.mul_comm (scale2Den 1 (ea1 + eb1 + (K : Int))) (scale2Den 1 (ea2 + eb2 + (K : Int))), ← Nat.mul_assoc]
    _ = scale2Num (sa2 * sb2) (ea2 + eb2 + (K : Int)) * 2 ^ K * scale2Den 1 (ea1 + eb1 + (K : Int)) := by
          rw [← hid2]
    _ = scale2Num (sa2 * sb2) (ea2 + eb2 + (K : Int)) * scale2Den 1 (ea1 + eb1 + (K : Int)) * 2 ^ K :=
          Nat.mul_right_comm _ _ _

theorem f64Mul_nonneg_mono (a1 a2 b1 b2 : F64)
    (ha1 : f64Canonical a1 = true) (ha2 : f64Canonical a2 = true)
    (hb1 : f64Canonical b1 = true) (hb2 : f64Canonical b2 = true)
    (he_a1 : f64ExpLe 300 a1 = true) (he_a2 : f64ExpLe 300 a2 = true)
    (he_b1 : f64ExpLe 300 b1 = true) (he_b2 : f64ExpLe 300 b2 = true)
    (hn_a1 : f64IsNonNeg a1 = true) (hn_a2 : f64IsNonNeg a2 = true)
    (hn_b1 : f64IsNonNeg b1 = true) (hn_b2 : f64IsNonNeg b2 = true)
    (hle_a : f64Le a1 a2 = true) (hle_b : f64Le b1 b2 = true) :
    f64Le (f64Mul a1 b1) (f64Mul a2 b2) = true := by
  have ha1f := f64ExpLe_isFinite he_a1
  have ha2f := f64ExpLe_isFinite he_a2
  have hb1f := f64ExpLe_isFinite he_b1
  have hb2f := f64ExpLe_isFinite he_b2
  have hmul_props : ∀ x y : F64, f64Canonical x = true → f64Canonical y = true →
      f64ExpLe 300 x = true → f64ExpLe 300 y = true →
      f64IsNonNeg x = true → f64IsNonNeg y = true →
      f64Canonical (f64Mul x y) = true ∧ f64IsFinite (f64Mul x y) = true ∧ f64IsNonNeg (f64Mul x y) = true := by
    intro x y hx hy hex hey hnx hny
    refine ⟨f64Mul_canonical x y, ?_, ?_⟩
    · have hm := f64Mul_expLe x y 300 300 hex hey (by omega) (by omega)
      exact f64ExpLe_isFinite hm
    · exact f64Mul_nonneg_finite x y hnx hny (f64ExpLe_isFinite hex) (f64ExpLe_isFinite hey)
  have hp1 := hmul_props a1 b1 ha1 hb1 he_a1 he_b1 hn_a1 hn_b1
  have hp2 := hmul_props a2 b2 ha2 hb2 he_a2 he_b2 hn_a2 hn_b2
  cases a1 with
  | zero na1 =>
    have hm1 : f64Scaled1074 (f64Mul (.zero na1) b1) = 0 := by
      cases b1 with
      | zero _ => simp [f64Mul, f64Scaled1074]
      | finite _ _ _ => simp [f64Mul, f64Scaled1074]
      | inf _ => simp [f64IsFinite] at hb1f
      | nan => simp [f64IsFinite] at hb1f
    rw [f64Le_iff_scaled1074 _ _ hp1.1 hp2.1 hp1.2.1 hp2.2.1, hm1]
    exact f64Scaled1074_nonneg _ hp2.2.2
  | finite na1 sa1 ea1 =>
    have hna1 : na1 = false := by simpa [f64IsNonNeg] using hn_a1
    subst hna1
    cases b1 with
    | zero nb1 =>
      have hm1 : f64Scaled1074 (f64Mul (.finite false sa1 ea1) (.zero nb1)) = 0 := by
        simp [f64Mul, f64Scaled1074]
      rw [f64Le_iff_scaled1074 _ _ hp1.1 hp2.1 hp1.2.1 hp2.2.1, hm1]
      exact f64Scaled1074_nonneg _ hp2.2.2
    | finite nb1 sb1 eb1 =>
      have hnb1 : nb1 = false := by simpa [f64IsNonNeg] using hn_b1
      subst hnb1
      have ha2_ne0 : ∃ sa2 ea2, a2 = .finite false sa2 ea2 := by
        cases a2 with
        | zero na2 =>
          exfalso
          have hsc := (f64Le_iff_scaled1074 _ _ ha1 ha2 ha1f ha2f).mp hle_a
          have hpos := f64Scaled1074_pos_of_nonneg_finite ha1
          rw [show f64Scaled1074 (.zero na2) = 0 from rfl] at hsc; omega
        | finite na2 sa2 ea2 =>
          have hna2 : na2 = false := by simpa [f64IsNonNeg] using hn_a2
          exact ⟨sa2, ea2, by subst hna2; rfl⟩
        | inf _ => simp [f64IsFinite] at ha2f
        | nan => simp [f64IsFinite] at ha2f
      have hb2_ne0 : ∃ sb2 eb2, b2 = .finite false sb2 eb2 := by
        cases b2 with
        | zero nb2 =>
          exfalso
          have hsc := (f64Le_iff_scaled1074 _ _ hb1 hb2 hb1f hb2f).mp hle_b
          have hpos := f64Scaled1074_pos_of_nonneg_finite hb1
          rw [show f64Scaled1074 (.zero nb2) = 0 from rfl] at hsc; omega
        | finite nb2 sb2 eb2 =>
          have hnb2 : nb2 = false := by simpa [f64IsNonNeg] using hn_b2
          exact ⟨sb2, eb2, by subst hnb2; rfl⟩
        | inf _ => simp [f64IsFinite] at hb2f
        | nan => simp [f64IsFinite] at hb2f
      obtain ⟨sa2, ea2, rfl⟩ := ha2_ne0
      obtain ⟨sb2, eb2, rfl⟩ := hb2_ne0
      change f64Le (roundRatio false (sa1 * sb1) 1 (ea1 + eb1)) (roundRatio false (sa2 * sb2) 1 (ea2 + eb2)) = true
      have hcan_a1 : -1074 ≤ ea1 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha1; omega
      have hcan_a2 : -1074 ≤ ea2 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha2; omega
      have hcan_b1 : -1074 ≤ eb1 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb1; omega
      have hcan_b2 : -1074 ≤ eb2 := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb2; omega
      have hea1' : 0 < sa1 ∧ sa1 < two53 ∧ ea1 ≤ 300 := by simpa [f64ExpLe] using he_a1
      have hea2' : 0 < sa2 ∧ sa2 < two53 ∧ ea2 ≤ 300 := by simpa [f64ExpLe] using he_a2
      have heb1' : 0 < sb1 ∧ sb1 < two53 ∧ eb1 ≤ 300 := by simpa [f64ExpLe] using he_b1
      have heb2' : 0 < sb2 ∧ sb2 < two53 ∧ eb2 ≤ 300 := by simpa [f64ExpLe] using he_b2
      have hlog_p1 : natLog2 (sa1 * sb1) ≤ 105 := by
        by_cases hl : 106 ≤ natLog2 (sa1 * sb1)
        · exfalso
          have := pow_natLog2_le (sa1 * sb1) (Nat.mul_pos hea1'.1 heb1'.1)
          have hpow : 2 ^ 106 ≤ 2 ^ natLog2 (sa1 * sb1) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          have hprod : sa1 * sb1 < two53 * two53 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hea1'.2.1 heb1'.1) (Nat.mul_le_mul_left two53 (Nat.le_of_lt heb1'.2.1))
          have h2106 : two53 * two53 = 2 ^ 106 := by rw [two53_pow_eq, ← Nat.pow_add]
          omega
        · omega
      have hlog_p2 : natLog2 (sa2 * sb2) ≤ 105 := by
        by_cases hl : 106 ≤ natLog2 (sa2 * sb2)
        · exfalso
          have := pow_natLog2_le (sa2 * sb2) (Nat.mul_pos hea2'.1 heb2'.1)
          have hpow : 2 ^ 106 ≤ 2 ^ natLog2 (sa2 * sb2) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          have hprod : sa2 * sb2 < two53 * two53 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hea2'.2.1 heb2'.1) (Nat.mul_le_mul_left two53 (Nat.le_of_lt heb2'.2.1))
          have h2106 : two53 * two53 = 2 ^ 106 := by rw [two53_pow_eq, ← Nat.pow_add]
          omega
        · omega
      have hex_p1 : (ea1 + eb1) + (natLog2 (sa1 * sb1) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
      have hex_p2 : (ea2 + eb2) + (natLog2 (sa2 * sb2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
      have hsc_a : sa1 * 2 ^ (ea1 + 1074).toNat ≤ sa2 * 2 ^ (ea2 + 1074).toNat := by
        have h := (f64Le_iff_scaled1074 _ _ ha1 ha2 ha1f ha2f).mp hle_a
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at h
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using h)
      have hsc_b : sb1 * 2 ^ (eb1 + 1074).toNat ≤ sb2 * 2 ^ (eb2 + 1074).toNat := by
        have h := (f64Le_iff_scaled1074 _ _ hb1 hb2 hb1f hb2f).mp hle_b
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at h
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using h)
      have hmul_sc : (sa1 * 2 ^ (ea1 + 1074).toNat) * (sb1 * 2 ^ (eb1 + 1074).toNat) ≤
          (sa2 * 2 ^ (ea2 + 1074).toNat) * (sb2 * 2 ^ (eb2 + 1074).toNat) :=
        Nat.mul_le_mul hsc_a hsc_b
      have hcross : scale2Num (sa1 * sb1) (ea1 + eb1 + 1074) * scale2Den 1 (ea2 + eb2 + 1074) ≤
          scale2Num (sa2 * sb2) (ea2 + eb2 + 1074) * scale2Den 1 (ea1 + eb1 + 1074) :=
        mul_cross_of_scaled_le sa1 sb1 sa2 sb2 1074 ea1 eb1 ea2 eb2 hcan_a1 hcan_a2 hcan_b1 hcan_b2 hmul_sc
      exact roundRatio_mono (sa1 * sb1) 1 (ea1 + eb1) (sa2 * sb2) 1 (ea2 + eb2) (by decide) (by decide)
        hex_p1 hex_p2 hcross
    | inf _ => simp [f64IsFinite] at hb1f
    | nan => simp [f64IsFinite] at hb1f
  | inf _ => simp [f64IsFinite] at ha1f
  | nan => simp [f64IsFinite] at ha1f

private theorem f64Canonical_normal_sig {sa : Nat} {ea : Int}
    (hc : f64Canonical (.finite false sa ea) = true) (hgt : -1074 < ea) :
    two52 ≤ sa ∧ sa < two53 ∧ ea ≤ 971 := by
  simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  omega

private theorem f64Canonical_lt_next_bound {sx sa : Nat} {ex ea : Int}
    (hcx : f64Canonical (.finite false sx ex) = true)
    (hca : f64Canonical (.finite false sa ea) = true)
    (hgt : -1074 < ea)
    (hlt : sx * 2 ^ (ex + 1074).toNat ≠ sa * 2 ^ (ea + 1074).toNat) :
    (sx * 2 ^ (ex + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 1 + 1074).toNat) ∨
    (sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea + 1074).toNat ≤ sx * 2 ^ (ex + 1074).toNat) := by
  have ⟨hsa_lo, hsa_hi, hea_hi⟩ := f64Canonical_normal_sig hca hgt
  have hcx_exp : -1074 ≤ ex ∧ sx < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcx
    omega
  by_cases hex_ge : ea ≤ ex
  · have hsplit : (ex + 1074).toNat = (ex - ea).toNat + (ea + 1074).toNat := by omega
    let sx' := sx * 2 ^ (ex - ea).toNat
    have hsx_eq : sx * 2 ^ (ex + 1074).toNat = sx' * 2 ^ (ea + 1074).toNat := by
      dsimp only [sx']; rw [hsplit, Nat.pow_add, Nat.mul_assoc]
    rw [hsx_eq] at hlt ⊢
    by_cases hle : sx' ≤ sa
    · have hlt' : sx' + 1 ≤ sa := by
        have hneq : sx' ≠ sa := fun h => hlt (congrArg (· * 2 ^ (ea + 1074).toNat) h)
        omega
      left
      have hsub := Nat.mul_le_mul_right (2 ^ (ea + 1074).toNat) hlt'
      rw [Nat.add_mul, Nat.one_mul] at hsub
      have hhalf : 2 ^ (ea - 1 + 1074).toNat ≤ 2 ^ (ea + 1074).toNat :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · right
      have hge1 : sa + 1 ≤ sx' := by omega
      have hadd := Nat.mul_le_mul_right (2 ^ (ea + 1074).toNat) hge1
      rw [Nat.add_mul, Nat.one_mul] at hadd
      exact hadd
  · left
    have hsplit : (ea + 1074).toNat = 1 + (ea - 1 - ex).toNat + (ex + 1074).toNat := by omega
    have hdiff_pow : (ea - 1 + 1074).toNat = (ea - 1 - ex).toNat + (ex + 1074).toNat := by omega
    have hmul_div : 2 ^ (ea - 1 + 1074).toNat = 2 ^ (ea - 1 - ex).toNat * 2 ^ (ex + 1074).toNat := by
      rw [hdiff_pow, Nat.pow_add]
    have htwo52_le_sa : two52 * 2 ^ (ea + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat :=
      Nat.mul_le_mul_right _ hsa_lo
    have hcomb : sx + 2 ^ (ea - 1 - ex).toNat ≤ two53 * 2 ^ (ea - 1 - ex).toNat := by
      by_cases hez : ea - 1 = ex
      · have h0 : (ea - 1 - ex).toNat = 0 := by omega
        rw [h0, Nat.pow_zero, Nat.mul_one]
        omega
      · have hgt0 : 0 < (ea - 1 - ex).toNat := by omega
        have hge2 : 2 ≤ 2 ^ (ea - 1 - ex).toNat := by
          have : 2 ^ 1 ≤ 2 ^ (ea - 1 - ex).toNat := Nat.pow_le_pow_right (by decide : 0 < 2) hgt0
          simpa using this
        have h1 : 2 * (two53 - 1) ≤ 2 ^ (ea - 1 - ex).toNat * (two53 - 1) :=
          Nat.mul_le_mul_right _ hge2
        have h2 : 2 ^ (ea - 1 - ex).toNat * two53 =
            2 ^ (ea - 1 - ex).toNat + 2 ^ (ea - 1 - ex).toNat * (two53 - 1) := by
          have htw : two53 = 1 + (two53 - 1) := by decide
          have h0 : 2 ^ (ea - 1 - ex).toNat * two53 = 2 ^ (ea - 1 - ex).toNat * (1 + (two53 - 1)) :=
            congrArg (2 ^ (ea - 1 - ex).toNat * ·) htw
          rw [Nat.mul_add, Nat.mul_one] at h0
          exact h0
        have h253_gt2 : two53 ≤ 2 * (two53 - 1) := by decide
        rw [Nat.mul_comm two53]
        omega
    have hscaled : (sx + 2 ^ (ea - 1 - ex).toNat) * 2 ^ (ex + 1074).toNat ≤
        (two53 * 2 ^ (ea - 1 - ex).toNat) * 2 ^ (ex + 1074).toNat :=
      Nat.mul_le_mul_right _ hcomb
    rw [Nat.add_mul, ← hmul_div] at hscaled
    have htwo53_mul : two53 = two52 * 2 := by decide
    have hrhs : (two53 * 2 ^ (ea - 1 - ex).toNat) * 2 ^ (ex + 1074).toNat =
        two52 * 2 ^ (ea + 1074).toNat := by
      rw [hsplit, Nat.pow_add, Nat.pow_add, Nat.pow_one, htwo53_mul]
      rw [Nat.mul_assoc two52 2 (2 ^ (ea - 1 - ex).toNat), Nat.mul_assoc]
    omega

private theorem f64Add_shift_gt_60_scaled1074 (sa : Nat) (ea eb : Int)
    (hca : f64Canonical (.finite false sa ea) = true)
    (heb : -1074 ≤ eb) (hsh : ea - eb > 60) (hea_hi : ea ≤ 300) :
    f64Scaled1074 (roundRatio false ((sa <<< 56) + 1) 1 (ea - 56)) =
      (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := by
  have hea_gt : -1074 < ea := by omega
  have ⟨hsa_lo, hsa_hi, _⟩ := f64Canonical_normal_sig hca hea_gt
  have hshl : sa <<< 56 = sa * 2 ^ 56 := by rw [Nat.shiftLeft_eq]
  have hnum_pos : 0 < (sa <<< 56) + 1 := Nat.succ_pos _
  have hlog : natLog2 ((sa <<< 56) + 1) ≤ 109 := by
    by_cases hl : 110 ≤ natLog2 ((sa <<< 56) + 1)
    · exfalso
      have hle_bd := pow_natLog2_le ((sa <<< 56) + 1) hnum_pos
      have hpow : 2 ^ 110 ≤ 2 ^ natLog2 ((sa <<< 56) + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      have hbd : (sa <<< 56) + 1 < 2 ^ 110 := by
        rw [hshl]
        have h2109 : two53 * 2 ^ 56 = 2 ^ 109 := by rw [two53_pow_eq, ← Nat.pow_add]
        have hlt1 : sa * 2 ^ 56 + 1 ≤ two53 * 2 ^ 56 := by
          have hm := Nat.mul_le_mul_right (2 ^ 56) (show sa + 1 ≤ two53 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm
          have h1le : 1 ≤ 2 ^ 56 := Nat.pow_pos (by decide : 0 < 2)
          exact Nat.le_trans (Nat.add_le_add_left h1le _) hm
        have hlt2 : 2 ^ 109 < 2 ^ 110 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
        exact Nat.lt_of_le_of_lt (Nat.le_trans hlt1 (Nat.le_of_eq h2109)) hlt2
      have hle_contr : 2 ^ 110 ≤ (sa <<< 56) + 1 := Nat.le_trans hpow hle_bd
      exact absurd hbd (Nat.not_lt.mpr hle_contr)
    · omega
  have hlog1 : natLog2 1 = 0 := by decide
  have hexp : (ea - 56) + (natLog2 ((sa <<< 56) + 1) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
  let res := roundRatio false ((sa <<< 56) + 1) 1 (ea - 56)
  have herr := roundRatio_scaled1074_error ((sa <<< 56) + 1) 1 (ea - 56) (by decide) hexp
  have hw_sc : f64Scaled1074 (.finite false sa ea) = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := rfl
  by_cases heq : f64Scaled1074 res = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat
  · exact heq
  · exfalso
    have hnr := roundRatio_nearest ((sa <<< 56) + 1) 1 (ea - 56) hnum_pos (by decide) hexp
      (.finite false sa ea) hca rfl rfl (fun h => heq h.symm)
    have hsc_den : scale2Den 1 ((ea - 56) + 1074) = 1 := by
      unfold scale2Den
      have hge : (ea - 56) + 1074 ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
    have hsc_num : scale2Num ((sa <<< 56) + 1) ((ea - 56) + 1074) =
        sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat := by
      unfold scale2Num
      have hge : (ea - 56) + 1074 ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
      have hpow56 : 56 + ((ea - 56) + 1074).toNat = (ea + 1074).toNat := by omega
      rw [hshl, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← Nat.pow_add, hpow56]
    have hnear := hnr.1
    dsimp only [res] at heq
    rw [hsc_num, hsc_den, Int.natCast_one, Int.mul_one, Int.mul_one, hw_sc] at hnear
    have hpow_half : 2 * 2 ^ (ea - 56 + 1074).toNat < 2 ^ (ea - 1 + 1074).toNat := by
      have h1 : 2 * 2 ^ (ea - 56 + 1074).toNat = 2 ^ ((ea - 56 + 1074).toNat + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hpow_le : 2 ^ (ea - 1 + 1074).toNat ≤ 2 ^ (ea + 1074).toNat :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hw_err : ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat -
        ((sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat : Nat) : Int)).natAbs =
        2 ^ (ea - 56 + 1074).toNat := by
      have hcast1 : ((sa * 2 ^ (ea + 1074).toNat : Nat) : Int) = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      rw [Int.natCast_add, hcast1]
      have hdiff : (sa : Int) * (2 : Int) ^ (ea + 1074).toNat -
          ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat + ((2 ^ (ea - 56 + 1074).toNat : Nat) : Int)) =
          -((2 ^ (ea - 56 + 1074).toNat : Nat) : Int) := by omega
      rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hw_err] at hnear
    dsimp only [res] at heq herr
    cases hrc : roundRatio false ((sa <<< 56) + 1) 1 (ea - 56) with
    | zero _ =>
      have hres_sc : f64Scaled1074 (roundRatio false ((sa <<< 56) + 1) 1 (ea - 56)) = 0 := by
        simp [hrc, f64Scaled1074]
      rw [hres_sc, Int.natCast_add] at hnear
      have hzero_le : 2 ^ (ea - 1 + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat := by
        have h1 : 1 ≤ sa := by
          have : 1 ≤ two52 := by decide
          omega
        exact Nat.le_trans hpow_le (Nat.le_mul_of_pos_left _ h1)
      have hsub : (0 : Int) - (((sa * 2 ^ (ea + 1074).toNat : Nat) : Int) + ((2 ^ (ea - 56 + 1074).toNat : Nat) : Int)) =
          -((sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat : Nat) : Int) := by
        rw [Int.natCast_add]; omega
      rw [hsub, Int.natAbs_neg, Int.natAbs_natCast] at hnear
      omega
    | finite nres sres eres =>
      have hnres_f : nres = false := by
        have h21 := herr.2.1; rw [hrc] at h21; simpa [f64IsNonNeg] using h21
      subst hnres_f
      have hc_res : f64Canonical (.finite false sres eres) = true := by rw [← hrc]; exact herr.2.2.1
      have hne_nat : sres * 2 ^ (eres + 1074).toNat ≠ sa * 2 ^ (ea + 1074).toNat := by
        intro h
        apply heq
        rw [hrc]
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
        have h1 : (sres : Int) * (2 : Int) ^ (eres + 1074).toNat = ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        have h2 : (sa : Int) * (2 : Int) ^ (ea + 1074).toNat = ((sa * 2 ^ (ea + 1074).toNat : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [h1, h2, h]
      have hres_sc : f64Scaled1074 (roundRatio false ((sa <<< 56) + 1) 1 (ea - 56)) =
          ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
        rw [hrc]; simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
      rcases f64Canonical_lt_next_bound hc_res hca hea_gt hne_nat with hlow | hhi
      · have hle_t : sres * 2 ^ (eres + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat := by
          omega
        have hsub : ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) -
            ((sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat : Nat) : Int) =
            -((sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat - sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
          rw [Int.ofNat_sub hle_t]; omega
        rw [hres_sc, hsub, Int.natAbs_neg, Int.natAbs_natCast] at hnear
        omega
      · have hgt_t : sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat ≤ sres * 2 ^ (eres + 1074).toNat := by
          omega
        have hsub : ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) -
            ((sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat : Nat) : Int) =
            ((sres * 2 ^ (eres + 1074).toNat - (sa * 2 ^ (ea + 1074).toNat + 2 ^ (ea - 56 + 1074).toNat) : Nat) : Int) :=
          (Int.ofNat_sub hgt_t).symm
        rw [hres_sc, hsub, Int.natAbs_natCast] at hnear
        omega
    | inf _ => have h1 := herr.1; rw [hrc] at h1; simp [f64IsFinite] at h1
    | nan => have h1 := herr.1; rw [hrc] at h1; simp [f64IsFinite] at h1

private theorem f64Add_nonneg_ordered_props (sa' sb' : Nat) (ea' eb' : Int)
    (hca : f64Canonical (.finite false sa' ea') = true)
    (hcb : f64Canonical (.finite false sb' eb') = true)
    (hge : eb' ≤ ea') (hea : ea' ≤ 300) :
    let shift := ea' - eb'
    let baseE := if shift > 60 then ea' - 56 else eb'
    let va := if shift > 60 then sa' <<< 56 else sa' <<< shift.toNat
    let vb := if shift > 60 then 1 else sb'
    let res := roundRatio false (va + vb) 1 baseE
    f64Canonical res = true ∧
    f64IsFinite res = true ∧
    f64IsNonNeg res = true ∧
    (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat ≤ f64Scaled1074 res ∧
    (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat ≤ f64Scaled1074 res ∧
    2 * two53 * (f64Scaled1074 res -
      ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat + (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat)).natAbs ≤
      2 * ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat + (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat).natAbs + two53 := by
  intro shift baseE va vb res
  have h252_pos : 0 < two52 := by decide
  have h252_lt : two52 < two53 := by decide
  have hcan_a : -1074 ≤ ea' ∧ 0 < sa' ∧ sa' < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hca
    rcases hca with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> omega
  have hcan_b : -1074 ≤ eb' ∧ 0 < sb' ∧ sb' < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcb
    rcases hcb with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> omega
  by_cases hsh : ea' - eb' > 60
  · have hea_gt : -1074 < ea' := by omega
    have ⟨hsa_lo, _, _⟩ := f64Canonical_normal_sig hca hea_gt
    have hbase : baseE = ea' - 56 := by simp [baseE, shift, hsh]
    have hva : va = sa' <<< 56 := by simp [va, shift, hsh]
    have hvb : vb = 1 := by simp [vb, shift, hsh]
    have hres_eq : res = roundRatio false ((sa' <<< 56) + 1) 1 (ea' - 56) := by
      simp [res, hbase, hva, hvb]
    have hsc_eq := f64Add_shift_gt_60_scaled1074 sa' ea' eb' hca hcan_b.1 hsh hea
    rw [← hres_eq] at hsc_eq
    have hb_lt_small : sb' * 2 ^ (eb' + 1074).toNat < 2 ^ (ea' - 8 + 1074).toNat := by
      have hpow_le : 2 ^ (eb' + 1074).toNat * two53 ≤ 2 ^ (ea' - 8 + 1074).toNat := by
        rw [two53_pow_eq, ← Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hm := Nat.mul_lt_mul_of_pos_right hcan_b.2.2 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (eb' + 1074).toNat)
      rw [Nat.mul_comm two53] at hm
      exact Nat.lt_of_lt_of_le hm hpow_le
    have hpow_a : 2 ^ (ea' - 8 + 1074).toNat ≤ sa' * 2 ^ (ea' + 1074).toNat := by
      have h1 : 2 ^ (ea' - 8 + 1074).toNat ≤ 2 ^ (ea' + 1074).toNat :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ hcan_a.2.1)
    have hlog_v : natLog2 ((sa' <<< 56) + 1) ≤ 109 := by
      by_cases hl : 110 ≤ natLog2 ((sa' <<< 56) + 1)
      · exfalso
        have hbd_le := pow_natLog2_le ((sa' <<< 56) + 1) (Nat.succ_pos _)
        have hpow : 2 ^ 110 ≤ 2 ^ natLog2 ((sa' <<< 56) + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        have h2109 : two53 * 2 ^ 56 = 2 ^ 109 := by rw [two53_pow_eq, ← Nat.pow_add]
        have hlt1 : sa' * 2 ^ 56 + 1 ≤ two53 * 2 ^ 56 := by
          have hm := Nat.mul_le_mul_right (2 ^ 56) (show sa' + 1 ≤ two53 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm
          have h1le : 1 ≤ 2 ^ 56 := Nat.pow_pos (by decide : 0 < 2)
          exact Nat.le_trans (Nat.add_le_add_left h1le _) hm
        have hlt2 : 2 ^ 109 < 2 ^ 110 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
        rw [Nat.shiftLeft_eq] at hbd_le hpow
        have hbad : 2 ^ 110 ≤ sa' * 2 ^ 56 + 1 := Nat.le_trans hpow hbd_le
        have hgood : sa' * 2 ^ 56 + 1 < 2 ^ 110 := Nat.lt_of_le_of_lt (Nat.le_trans hlt1 (Nat.le_of_eq h2109)) hlt2
        exact absurd hgood (Nat.not_lt.mpr hbad)
      · omega
    have hlog1 : natLog2 1 = 0 := by decide
    have herr := roundRatio_scaled1074_error ((sa' <<< 56) + 1) 1 (ea' - 56) (by decide) (by omega)
    rw [← hres_eq] at herr
    refine ⟨herr.2.2.1, herr.1, herr.2.1, by omega, ?_, ?_⟩
    · have hb_i : (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat = ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have ha_i : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat = ((sa' * 2 ^ (ea' + 1074).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      omega
    · have hb_i : (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat = ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have ha_i : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat = ((sa' * 2 ^ (ea' + 1074).toNat : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have hdiff_b : (f64Scaled1074 res -
          ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat + (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat)).natAbs =
          sb' * 2 ^ (eb' + 1074).toNat := by
        rw [hsc_eq, hb_i]
        have hsub : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat -
            ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat + ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int)) =
            -((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) := by omega
        rw [hsub, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hdiff_b]
      have hmul_b : 2 * two53 * (sb' * 2 ^ (eb' + 1074).toNat) ≤ 2 * (sa' * 2 ^ (ea' + 1074).toNat) := by
        have hm1 : two53 * (sb' * 2 ^ (eb' + 1074).toNat) ≤ 2 ^ 53 * 2 ^ (ea' - 8 + 1074).toNat := by
          rw [two53_pow_eq]
          exact Nat.mul_le_mul_left (2 ^ 53) (Nat.le_of_lt hb_lt_small)
        have hm2 : 2 ^ 53 * 2 ^ (ea' - 8 + 1074).toNat ≤ two52 * 2 ^ (ea' + 1074).toNat := by
          rw [two52_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h2sa : two52 * 2 ^ (ea' + 1074).toNat ≤ sa' * 2 ^ (ea' + 1074).toNat :=
          Nat.mul_le_mul_right _ hsa_lo
        have hstep : two53 * (sb' * 2 ^ (eb' + 1074).toNat) ≤ sa' * 2 ^ (ea' + 1074).toNat :=
          Nat.le_trans hm1 (Nat.le_trans hm2 h2sa)
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 hstep
      have hsum_nat : ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat +
          (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat).natAbs =
          sa' * 2 ^ (ea' + 1074).toNat + sb' * 2 ^ (eb' + 1074).toNat := by
        rw [ha_i, hb_i, ← Int.natCast_add, Int.natAbs_natCast]
      rw [hsum_nat]
      omega
  · have hsh_le : ea' - eb' ≤ 60 := by omega
    have hbase : baseE = eb' := by simp [baseE, shift, hsh]
    have hva : va = sa' <<< (ea' - eb').toNat := by simp [va, shift, hsh]
    have hvb : vb = sb' := by simp [vb, shift, hsh]
    have hres_eq : res = roundRatio false ((sa' <<< (ea' - eb').toNat) + sb') 1 eb' := by
      simp [res, hbase, hva, hvb]
    have hnum_eq : ((sa' <<< (ea' - eb').toNat) + sb') * 2 ^ (eb' + 1074).toNat =
        sa' * 2 ^ (ea' + 1074).toNat + sb' * 2 ^ (eb' + 1074).toNat := by
      have hpow : (ea' - eb').toNat + (eb' + 1074).toNat = (ea' + 1074).toNat := by omega
      rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
    have hlog_v : natLog2 ((sa' <<< (ea' - eb').toNat) + sb') ≤ 114 := by
      by_cases hl : 115 ≤ natLog2 ((sa' <<< (ea' - eb').toNat) + sb')
      · exfalso
        have hbd_le := pow_natLog2_le ((sa' <<< (ea' - eb').toNat) + sb') (Nat.pos_of_ne_zero (by omega))
        have hpow : 2 ^ 115 ≤ 2 ^ natLog2 ((sa' <<< (ea' - eb').toNat) + sb') := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        have hsh_le60 : 2 ^ (ea' - eb').toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have ha_lt : sa' <<< (ea' - eb').toNat < 2 ^ 113 := by
          rw [Nat.shiftLeft_eq]
          have hm1 : sa' * 2 ^ (ea' - eb').toNat ≤ sa' * 2 ^ 60 := Nat.mul_le_mul_left sa' hsh_le60
          have hm2 : sa' * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hcan_a.2.2 (Nat.pow_pos (by decide : 0 < 2))
          have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
          omega
        have hb_lt : sb' < 2 ^ 113 := by
          have h53_113 : two53 ≤ 2 ^ 113 := by rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
          omega
        have hbd : (sa' <<< (ea' - eb').toNat) + sb' < 2 ^ 115 := by
          have h1 : (sa' <<< (ea' - eb').toNat) + sb' < 2 ^ 113 + 2 ^ 113 := Nat.add_lt_add ha_lt hb_lt
          have h2 : 2 ^ 113 + 2 ^ 113 = 2 ^ 114 := by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
          have h3 : 2 ^ 114 < 2 ^ 115 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
          exact Nat.lt_trans (Nat.lt_of_lt_of_eq h1 h2) h3
        exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hbd_le))
      · omega
    have hlog1 : natLog2 1 = 0 := by decide
    have hexp : eb' + (natLog2 ((sa' <<< (ea' - eb').toNat) + sb') : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
    have herr := roundRatio_scaled1074_error ((sa' <<< (ea' - eb').toNat) + sb') 1 eb' (by decide) hexp
    have hsc_den : scale2Den 1 (eb' + 1074) = 1 := by
      unfold scale2Den
      have hge0 : eb' + 1074 ≥ 0 := by omega
      simp only [hge0, ↓reduceIte]
    have hsc_num : scale2Num ((sa' <<< (ea' - eb').toNat) + sb') (eb' + 1074) =
        sa' * 2 ^ (ea' + 1074).toNat + sb' * 2 ^ (eb' + 1074).toNat := by
      unfold scale2Num
      have hge0 : eb' + 1074 ≥ 0 := by omega
      simp only [hge0, ↓reduceIte]
      exact hnum_eq
    rw [← hres_eq, hsc_den, hsc_num] at herr
    dsimp only at herr
    rw [Int.natCast_one, Int.mul_one, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at herr
    have htwo_cast : ((2 : Nat) : Int) = (2 : Int) := rfl
    rw [htwo_cast] at herr
    have ha_i : ((2 : Nat) : Int) = (2 : Int) := rfl
    have hge_a : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat ≤ f64Scaled1074 res := by
      by_cases hok : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat ≤ f64Scaled1074 res
      · exact hok
      · exfalso
        have hnr := roundRatio_nearest ((sa' <<< (ea' - eb').toNat) + sb') 1 eb'
          (Nat.pos_of_ne_zero (by omega)) (by decide) hexp (.finite false sa' ea') hca rfl rfl
          (by rw [← hres_eq]; intro h; have : (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat = f64Scaled1074 res := h; omega)
        have hnear := hnr.1
        rw [← hres_eq, hsc_den, hsc_num, Int.natCast_one, Int.mul_one, Int.mul_one] at hnear
        have hw_s : f64Scaled1074 (.finite false sa' ea') = (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat := rfl
        rw [hw_s] at hnear
        have hne_sb : 0 < sb' * 2 ^ (eb' + 1074).toNat := Nat.mul_pos hcan_b.2.1 (Nat.pow_pos (by decide : 0 < 2))
        have hca_s : ((sa' * 2 ^ (ea' + 1074).toNat : Nat) : Int) = (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        have hcb_s : ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) = (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [Int.natCast_add, hca_s, hcb_s] at hnear
        omega
    have hge_b : (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat ≤ f64Scaled1074 res := by
      by_cases hok : (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat ≤ f64Scaled1074 res
      · exact hok
      · exfalso
        have hnr := roundRatio_nearest ((sa' <<< (ea' - eb').toNat) + sb') 1 eb'
          (Nat.pos_of_ne_zero (by omega)) (by decide) hexp (.finite false sb' eb') hcb rfl rfl
          (by rw [← hres_eq]; intro h; have : (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat = f64Scaled1074 res := h; omega)
        have hnear := hnr.1
        rw [← hres_eq, hsc_den, hsc_num, Int.natCast_one, Int.mul_one, Int.mul_one] at hnear
        have hw_s : f64Scaled1074 (.finite false sb' eb') = (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat := rfl
        rw [hw_s] at hnear
        have hca_s : ((sa' * 2 ^ (ea' + 1074).toNat : Nat) : Int) = (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        have hcb_s : ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) = (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [Int.natCast_add, hca_s, hcb_s] at hnear
        omega
    refine ⟨herr.2.2.1, herr.1, herr.2.1, hge_a, hge_b, ?_⟩
    have hsum_nat : ((sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat + (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat).natAbs =
        sa' * 2 ^ (ea' + 1074).toNat + sb' * 2 ^ (eb' + 1074).toNat := by
      have hca_s : ((sa' * 2 ^ (ea' + 1074).toNat : Nat) : Int) = (sa' : Int) * (2 : Int) ^ (ea' + 1074).toNat := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      have hcb_s : ((sb' * 2 ^ (eb' + 1074).toNat : Nat) : Int) = (sb' : Int) * (2 : Int) ^ (eb' + 1074).toNat := by
        rw [Int.natCast_mul, Int.natCast_pow]; rfl
      rw [← hca_s, ← hcb_s, ← Int.natCast_add, Int.natAbs_natCast]
    rw [hsum_nat]
    exact herr.2.2.2

theorem f64Add_nonneg_props (a b : F64)
    (ha : f64Canonical a = true) (hb : f64Canonical b = true)
    (hea : f64ExpLe 300 a = true) (heb : f64ExpLe 300 b = true)
    (hna : f64IsNonNeg a = true) (hnb : f64IsNonNeg b = true) :
    f64Canonical (f64Add a b) = true ∧
    f64IsFinite (f64Add a b) = true ∧
    f64IsNonNeg (f64Add a b) = true ∧
    f64Scaled1074 a ≤ f64Scaled1074 (f64Add a b) ∧
    f64Scaled1074 b ≤ f64Scaled1074 (f64Add a b) ∧
    2 * two53 * (f64Scaled1074 (f64Add a b) - (f64Scaled1074 a + f64Scaled1074 b)).natAbs ≤
      2 * (f64Scaled1074 a + f64Scaled1074 b).natAbs + two53 := by
  cases a with
  | zero na =>
    cases b with
    | zero nb =>
      simp [f64Add, f64Scaled1074, f64Canonical, f64IsFinite, f64IsNonNeg]
    | finite nb sb eb =>
      have hnb' : nb = false := by simpa [f64IsNonNeg] using hnb
      subst hnb'
      have hres : f64Add (.zero na) (.finite false sb eb) = .finite false sb eb := rfl
      rw [hres]
      have hsc_z : f64Scaled1074 (.zero na) = 0 := rfl
      have hsc_b : 0 ≤ f64Scaled1074 (.finite false sb eb) := f64Scaled1074_nonneg _ hnb
      refine ⟨hb, rfl, rfl, ?_, Int.le_refl _, ?_⟩
      · rw [hsc_z]; exact hsc_b
      · rw [hsc_z, Int.zero_add, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
        exact Nat.zero_le _
    | inf _ => simp [f64ExpLe] at heb
    | nan => simp [f64ExpLe] at heb
  | finite na sa ea =>
    have hna' : na = false := by simpa [f64IsNonNeg] using hna
    subst hna'
    cases b with
    | zero nb =>
      have hres : f64Add (.finite false sa ea) (.zero nb) = .finite false sa ea := rfl
      rw [hres]
      have hsc_z : f64Scaled1074 (.zero nb) = 0 := rfl
      have hsc_a : 0 ≤ f64Scaled1074 (.finite false sa ea) := f64Scaled1074_nonneg _ hna
      refine ⟨ha, rfl, rfl, Int.le_refl _, ?_, ?_⟩
      · rw [hsc_z]; exact hsc_a
      · rw [hsc_z, Int.add_zero, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
        exact Nat.zero_le _
    | finite nb sb eb =>
      have hnb' : nb = false := by simpa [f64IsNonNeg] using hnb
      subst hnb'
      have hea_lt : ea ≤ 300 := by
        simp only [f64ExpLe, decide_eq_true_eq] at hea; omega
      have heb_lt : eb ≤ 300 := by
        simp only [f64ExpLe, decide_eq_true_eq] at heb; omega
      by_cases hlt : ea < eb
      · have hord := f64Add_nonneg_ordered_props sb sa eb ea hb ha (by omega) heb_lt
        dsimp only at hord
        have heq_f : f64Add (.finite false sa ea) (.finite false sb eb) =
            roundRatio false ((if eb - ea > 60 then sb <<< 56 else sb <<< (eb - ea).toNat) +
              (if eb - ea > 60 then 1 else sa)) 1 (if eb - ea > 60 then eb - 56 else ea) := by
          by_cases h60 : eb - ea > 60 <;> simp [f64Add, hlt, h60]
        rw [heq_f]
        have hsc_a : f64Scaled1074 (.finite false sa ea) = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := rfl
        have hsc_b : f64Scaled1074 (.finite false sb eb) = (sb : Int) * (2 : Int) ^ (eb + 1074).toNat := rfl
        rw [hsc_a, hsc_b, Int.add_comm ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat)]
        exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.2.1, hord.2.2.2.1, hord.2.2.2.2.2⟩
      · have hord := f64Add_nonneg_ordered_props sa sb ea eb ha hb (by omega) hea_lt
        dsimp only at hord
        have heq_f : f64Add (.finite false sa ea) (.finite false sb eb) =
            roundRatio false ((if ea - eb > 60 then sa <<< 56 else sa <<< (ea - eb).toNat) +
              (if ea - eb > 60 then 1 else sb)) 1 (if ea - eb > 60 then ea - 56 else eb) := by
          by_cases h60 : ea - eb > 60 <;> simp [f64Add, hlt, h60]
        rw [heq_f]
        exact hord
    | inf _ => simp [f64ExpLe] at heb
    | nan => simp [f64ExpLe] at heb
  | inf _ => simp [f64ExpLe] at hea
  | nan => simp [f64ExpLe] at hea

private theorem add_cross_of_scaled_le (sa1 sb1 sa2 sb2 K : Nat) (ea1 eb1 ea2 eb2 : Int)
    (hge1 : eb1 ≤ ea1) (hge2 : eb2 ≤ ea2) (hsh1 : ea1 - eb1 ≤ 60) (hsh2 : ea2 - eb2 ≤ 60)
    (hcan_b1 : -(K : Int) ≤ eb1) (hcan_b2 : -(K : Int) ≤ eb2)
    (hle : sa1 * 2 ^ (ea1 + (K : Int)).toNat + sb1 * 2 ^ (eb1 + (K : Int)).toNat ≤
      sa2 * 2 ^ (ea2 + (K : Int)).toNat + sb2 * 2 ^ (eb2 + (K : Int)).toNat) :
    scale2Num ((sa1 <<< (ea1 - eb1).toNat) + sb1) (eb1 + (K : Int)) * scale2Den 1 (eb2 + (K : Int)) ≤
      scale2Num ((sa2 <<< (ea2 - eb2).toNat) + sb2) (eb2 + (K : Int)) * scale2Den 1 (eb1 + (K : Int)) := by
  have h1 : scale2Num ((sa1 <<< (ea1 - eb1).toNat) + sb1) (eb1 + (K : Int)) =
      sa1 * 2 ^ (ea1 + (K : Int)).toNat + sb1 * 2 ^ (eb1 + (K : Int)).toNat := by
    unfold scale2Num
    have hp : eb1 + (K : Int) ≥ 0 := by omega
    simp only [hp, ↓reduceIte]
    have hpow : (ea1 - eb1).toNat + (eb1 + (K : Int)).toNat = (ea1 + (K : Int)).toNat := by omega
    rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
  have h2 : scale2Num ((sa2 <<< (ea2 - eb2).toNat) + sb2) (eb2 + (K : Int)) =
      sa2 * 2 ^ (ea2 + (K : Int)).toNat + sb2 * 2 ^ (eb2 + (K : Int)).toNat := by
    unfold scale2Num
    have hp : eb2 + (K : Int) ≥ 0 := by omega
    simp only [hp, ↓reduceIte]
    have hpow : (ea2 - eb2).toNat + (eb2 + (K : Int)).toNat = (ea2 + (K : Int)).toNat := by omega
    rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
  have hd1 : scale2Den 1 (eb1 + (K : Int)) = 1 := by
    unfold scale2Den; simp only [show eb1 + (K : Int) ≥ 0 by omega, ↓reduceIte]
  have hd2 : scale2Den 1 (eb2 + (K : Int)) = 1 := by
    unfold scale2Den; simp only [show eb2 + (K : Int) ≥ 0 by omega, ↓reduceIte]
  rw [h1, h2, hd1, hd2, Nat.mul_one, Nat.mul_one]
  exact hle

theorem f64Add_nonneg_mono (a1 a2 b1 b2 : F64)
    (ha1 : f64Canonical a1 = true) (ha2 : f64Canonical a2 = true)
    (hb1 : f64Canonical b1 = true) (hb2 : f64Canonical b2 = true)
    (he_a1 : f64ExpLe 300 a1 = true) (he_a2 : f64ExpLe 300 a2 = true)
    (he_b1 : f64ExpLe 300 b1 = true) (he_b2 : f64ExpLe 300 b2 = true)
    (hn_a1 : f64IsNonNeg a1 = true) (hn_a2 : f64IsNonNeg a2 = true)
    (hn_b1 : f64IsNonNeg b1 = true) (hn_b2 : f64IsNonNeg b2 = true)
    (hle_a : f64Le a1 a2 = true) (hle_b : f64Le b1 b2 = true) :
    f64Le (f64Add a1 b1) (f64Add a2 b2) = true := by
  have hp1 := f64Add_nonneg_props a1 b1 ha1 hb1 he_a1 he_b1 hn_a1 hn_b1
  have hp2 := f64Add_nonneg_props a2 b2 ha2 hb2 he_a2 he_b2 hn_a2 hn_b2
  rw [f64Le_iff_scaled1074 _ _ hp1.1 hp2.1 hp1.2.1 hp2.2.1]
  have ha1f := f64ExpLe_isFinite he_a1
  have ha2f := f64ExpLe_isFinite he_a2
  have hb1f := f64ExpLe_isFinite he_b1
  have hb2f := f64ExpLe_isFinite he_b2
  have hsca := (f64Le_iff_scaled1074 a1 a2 ha1 ha2 ha1f ha2f).mp hle_a
  have hscb := (f64Le_iff_scaled1074 b1 b2 hb1 hb2 hb1f hb2f).mp hle_b
  cases a1 with
  | zero na1 =>
    have hm1 : f64Scaled1074 (f64Add (.zero na1) b1) = f64Scaled1074 b1 := by
      cases b1 with
      | zero _ => simp [f64Add, f64Scaled1074]
      | finite _ _ _ => simp [f64Add, f64Scaled1074]
      | inf _ => simp [f64IsFinite] at hb1f
      | nan => simp [f64IsFinite] at hb1f
    rw [hm1]; exact Int.le_trans hscb hp2.2.2.2.2.1
  | finite na1 sa1 ea1 =>
    have hna1 : na1 = false := by simpa [f64IsNonNeg] using hn_a1
    subst hna1
    cases b1 with
    | zero nb1 =>
      have hm1 : f64Scaled1074 (f64Add (.finite false sa1 ea1) (.zero nb1)) =
          f64Scaled1074 (.finite false sa1 ea1) := by
        simp [f64Add]
      rw [hm1]; exact Int.le_trans hsca hp2.2.2.2.1
    | finite nb1 sb1 eb1 =>
      have hnb1 : nb1 = false := by simpa [f64IsNonNeg] using hn_b1
      subst hnb1
      have ha2_ne0 : ∃ sa2 ea2, a2 = .finite false sa2 ea2 := by
        cases a2 with
        | zero na2 =>
          exfalso; have hpos := f64Scaled1074_pos_of_nonneg_finite ha1
          rw [show f64Scaled1074 (.zero na2) = 0 from rfl] at hsca; omega
        | finite na2 sa2 ea2 =>
          have hna2 : na2 = false := by simpa [f64IsNonNeg] using hn_a2
          exact ⟨sa2, ea2, by subst hna2; rfl⟩
        | inf _ => simp [f64IsFinite] at ha2f
        | nan => simp [f64IsFinite] at ha2f
      have hb2_ne0 : ∃ sb2 eb2, b2 = .finite false sb2 eb2 := by
        cases b2 with
        | zero nb2 =>
          exfalso; have hpos := f64Scaled1074_pos_of_nonneg_finite hb1
          rw [show f64Scaled1074 (.zero nb2) = 0 from rfl] at hscb; omega
        | finite nb2 sb2 eb2 =>
          have hnb2 : nb2 = false := by simpa [f64IsNonNeg] using hn_b2
          exact ⟨sb2, eb2, by subst hnb2; rfl⟩
        | inf _ => simp [f64IsFinite] at hb2f
        | nan => simp [f64IsFinite] at hb2f
      obtain ⟨sa2, ea2, rfl⟩ := ha2_ne0
      obtain ⟨sb2, eb2, rfl⟩ := hb2_ne0
      have hfin_aux : ∀ (p1 p2 q1 q2 : Nat) (ep1 ep2 eq1 eq2 : Int),
          f64Canonical (.finite false p1 ep1) = true → f64Canonical (.finite false p2 ep2) = true →
          f64Canonical (.finite false q1 eq1) = true → f64Canonical (.finite false q2 eq2) = true →
          ep2 ≤ ep1 → eq2 ≤ eq1 → ep1 ≤ 300 → eq1 ≤ 300 →
          p1 * 2 ^ (ep1 + 1074).toNat + p2 * 2 ^ (ep2 + 1074).toNat ≤
            q1 * 2 ^ (eq1 + 1074).toNat + q2 * 2 ^ (eq2 + 1074).toNat →
          let r1 := roundRatio false ((if ep1 - ep2 > 60 then p1 <<< 56 else p1 <<< (ep1 - ep2).toNat) +
              (if ep1 - ep2 > 60 then 1 else p2)) 1 (if ep1 - ep2 > 60 then ep1 - 56 else ep2)
          let r2 := roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
              (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2)
          f64Scaled1074 r1 ≤ f64Scaled1074 r2 := by
        intro p1 p2 q1 q2 ep1 ep2 eq1 eq2 hcp1 hcp2 hcq1 hcq2 hge_p hge_q hep1 heq1 hsum_le
        have hp_props := f64Add_nonneg_ordered_props p1 p2 ep1 ep2 hcp1 hcp2 hge_p hep1
        have hq_props := f64Add_nonneg_ordered_props q1 q2 eq1 eq2 hcq1 hcq2 hge_q heq1
        dsimp only at hp_props hq_props
        have h252_pos : 0 < two52 := by decide
        have h252_lt : two52 < two53 := by decide
        have get_can : ∀ s : Nat, ∀ e : Int, f64Canonical (.finite false s e) = true →
            -1074 ≤ e ∧ 0 < s ∧ s < two53 := by
          intro s e hc
          simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> omega
        have hp1c := get_can p1 ep1 hcp1
        have hp2c := get_can p2 ep2 hcp2
        have hq1c := get_can q1 eq1 hcq1
        have hq2c := get_can q2 eq2 hcq2
        by_cases hsh1 : ep1 - ep2 > 60
        · have hsc1 := f64Add_shift_gt_60_scaled1074 p1 ep1 ep2 hcp1 hp2c.1 hsh1 hep1
          have hr1_eq : roundRatio false ((if ep1 - ep2 > 60 then p1 <<< 56 else p1 <<< (ep1 - ep2).toNat) +
              (if ep1 - ep2 > 60 then 1 else p2)) 1 (if ep1 - ep2 > 60 then ep1 - 56 else ep2) =
              roundRatio false ((p1 <<< 56) + 1) 1 (ep1 - 56) := by simp [hsh1]
          dsimp only
          rw [hr1_eq, hsc1]
          by_cases hsh2 : eq1 - eq2 > 60
          · have hsc2 := f64Add_shift_gt_60_scaled1074 q1 eq1 eq2 hcq1 hq2c.1 hsh2 heq1
            have hr2_eq : roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
                (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2) =
                roundRatio false ((q1 <<< 56) + 1) 1 (eq1 - 56) := by simp [hsh2]
            rw [hr2_eq, hsc2]
            have hq1_gt : -1074 < eq1 := by omega
            have hq2_lt_pow : q2 * 2 ^ (eq2 + 1074).toNat < 2 ^ (eq1 + 1074).toNat := by
              have hm := Nat.mul_lt_mul_of_pos_right hq2c.2.2 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (eq2 + 1074).toNat)
              have hpow : two53 * 2 ^ (eq2 + 1074).toNat ≤ 2 ^ (eq1 + 1074).toNat := by
                rw [two53_pow_eq, ← Nat.pow_add]
                exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              omega
            by_cases hpq : (p1 : Int) * (2 : Int) ^ (ep1 + 1074).toNat ≤ (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat
            · exact hpq
            · exfalso
              have hp1_gt : q1 * 2 ^ (eq1 + 1074).toNat < p1 * 2 ^ (ep1 + 1074).toNat := by
                have h1 : ((p1 * 2 ^ (ep1 + 1074).toNat : Nat) : Int) = (p1 : Int) * (2 : Int) ^ (ep1 + 1074).toNat := by
                  rw [Int.natCast_mul, Int.natCast_pow]; rfl
                have h2 : ((q1 * 2 ^ (eq1 + 1074).toNat : Nat) : Int) = (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat := by
                  rw [Int.natCast_mul, Int.natCast_pow]; rfl
                omega
              rcases f64Canonical_lt_next_bound hcp1 hcq1 hq1_gt (by omega) with hlo | hhi
              · have hpow_pos : 0 < 2 ^ (eq1 - 1 + 1074).toNat := Nat.pow_pos (by decide : 0 < 2)
                omega
              · omega
          · by_cases hle2 : (p1 : Int) * (2 : Int) ^ (ep1 + 1074).toNat ≤
                f64Scaled1074 (roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
                  (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2))
            · exact hle2
            · exfalso
              have hhr2 : roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
                  (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2) =
                  roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2 := by simp [hsh2]
              rw [hhr2] at hle2
              have hnum_eq : ((q1 <<< (eq1 - eq2).toNat) + q2) * 2 ^ (eq2 + 1074).toNat =
                  q1 * 2 ^ (eq1 + 1074).toNat + q2 * 2 ^ (eq2 + 1074).toNat := by
                have hpow : (eq1 - eq2).toNat + (eq2 + 1074).toNat = (eq1 + 1074).toNat := by omega
                rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
              have hlog_v : natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) ≤ 114 := by
                by_cases hl : 115 ≤ natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2)
                · exfalso
                  have hbd_le := pow_natLog2_le ((q1 <<< (eq1 - eq2).toNat) + q2) (Nat.add_pos_right _ hq2c.2.1)
                  have hpow : 2 ^ 115 ≤ 2 ^ natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
                  have hsh_le60 : 2 ^ (eq1 - eq2).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                  have ha_lt : q1 <<< (eq1 - eq2).toNat < 2 ^ 113 := by
                    rw [Nat.shiftLeft_eq]
                    have hm1 : q1 * 2 ^ (eq1 - eq2).toNat ≤ q1 * 2 ^ 60 := Nat.mul_le_mul_left q1 hsh_le60
                    have hm2 : q1 * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hq1c.2.2 (Nat.pow_pos (by decide : 0 < 2))
                    have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
                    omega
                  have hb_lt : q2 < 2 ^ 113 := by
                    have h53_113 : two53 ≤ 2 ^ 113 := by rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
                    omega
                  have hbd : (q1 <<< (eq1 - eq2).toNat) + q2 < 2 ^ 115 := by
                    have h1 : (q1 <<< (eq1 - eq2).toNat) + q2 < 2 ^ 113 + 2 ^ 113 := Nat.add_lt_add ha_lt hb_lt
                    have h2 : 2 ^ 113 + 2 ^ 113 = 2 ^ 114 := by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
                    have h3 : 2 ^ 114 < 2 ^ 115 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                    exact Nat.lt_trans (Nat.lt_of_lt_of_eq h1 h2) h3
                  exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hbd_le))
                · omega
              have hlog1 : natLog2 1 = 0 := by decide
              have hexpq : eq2 + (natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
              have hne_rr : f64Scaled1074 (.finite false p1 ep1) ≠
                  f64Scaled1074 (roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2) := by
                intro h; apply hle2; rw [← h]; exact Int.le_refl _
              have hnr := roundRatio_nearest ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2
                (Nat.add_pos_right _ hq2c.2.1) (by decide) hexpq (.finite false p1 ep1) hcp1 rfl rfl hne_rr
              have hnear := hnr.1
              have hsc_den : scale2Den 1 (eq2 + 1074) = 1 := by
                unfold scale2Den; simp only [show eq2 + 1074 ≥ 0 by omega, ↓reduceIte]
              have hsc_num : scale2Num ((q1 <<< (eq1 - eq2).toNat) + q2) (eq2 + 1074) =
                  q1 * 2 ^ (eq1 + 1074).toNat + q2 * 2 ^ (eq2 + 1074).toNat := by
                unfold scale2Num; simp only [show eq2 + 1074 ≥ 0 by omega, ↓reduceIte]; exact hnum_eq
              rw [hsc_den, hsc_num, Int.natCast_one, Int.mul_one, Int.mul_one] at hnear
              have hw_s : f64Scaled1074 (.finite false p1 ep1) = (p1 : Int) * (2 : Int) ^ (ep1 + 1074).toNat := rfl
              rw [hw_s] at hnear
              have hp1_i : ((p1 * 2 ^ (ep1 + 1074).toNat : Nat) : Int) = (p1 : Int) * (2 : Int) ^ (ep1 + 1074).toNat := by
                rw [Int.natCast_mul, Int.natCast_pow]; rfl
              rw [Int.natCast_add, ← hp1_i] at hnear
              rw [← hp1_i] at hle2
              have hq_nn : 0 ≤ f64Scaled1074 (roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2) := by
                rw [← hhr2]; exact f64Scaled1074_nonneg _ hq_props.2.2.1
              have hp1_le_sum : p1 * 2 ^ (ep1 + 1074).toNat ≤ q1 * 2 ^ (eq1 + 1074).toNat + q2 * 2 ^ (eq2 + 1074).toNat :=
                Nat.le_trans (Nat.le_add_right _ _) hsum_le
              omega
        · by_cases hsh2 : eq1 - eq2 > 60
          · have hsc2 := f64Add_shift_gt_60_scaled1074 q1 eq1 eq2 hcq1 hq2c.1 hsh2 heq1
            have hr1_eq : roundRatio false ((if ep1 - ep2 > 60 then p1 <<< 56 else p1 <<< (ep1 - ep2).toNat) +
                (if ep1 - ep2 > 60 then 1 else p2)) 1 (if ep1 - ep2 > 60 then ep1 - 56 else ep2) =
                roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2 := by simp [hsh1]
            have hr2_eq : roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
                (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2) =
                roundRatio false ((q1 <<< 56) + 1) 1 (eq1 - 56) := by simp [hsh2]
            dsimp only
            rw [hr1_eq, hr2_eq, hsc2]
            by_cases hle1 : f64Scaled1074 (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) ≤
                (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat
            · exact hle1
            · exfalso
              have hr1_can : f64Canonical (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) = true := by
                rw [← hr1_eq]; exact hp_props.1
              have hr1_nn : f64IsNonNeg (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) = true := by
                rw [← hr1_eq]; exact hp_props.2.2.1
              have hr1_fin : f64IsFinite (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) = true := by
                rw [← hr1_eq]; exact hp_props.2.1
              have hr1_pos : (0 : Int) < f64Scaled1074 (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) := by
                have h0 : (0 : Int) ≤ (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat :=
                  Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2))
                omega
              cases hrc1 : roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2 with
              | zero _ => rw [hrc1] at hr1_pos; simp [f64Scaled1074] at hr1_pos
              | inf _ => rw [hrc1] at hr1_fin; simp [f64IsFinite] at hr1_fin
              | nan => rw [hrc1] at hr1_fin; simp [f64IsFinite] at hr1_fin
              | finite nr1 sr1 er1 =>
                have hnr1f : nr1 = false := by rw [hrc1] at hr1_nn; simpa [f64IsNonNeg] using hr1_nn
                subst hnr1f
                rw [hrc1] at hr1_can
                have hq1_gt : -1074 < eq1 := by omega
                have hsc_sr1 : f64Scaled1074 (.finite false sr1 er1) = (sr1 : Int) * (2 : Int) ^ (er1 + 1074).toNat := rfl
                rw [← hrc1] at hsc_sr1
                have hsr_i : ((sr1 * 2 ^ (er1 + 1074).toNat : Nat) : Int) = (sr1 : Int) * (2 : Int) ^ (er1 + 1074).toNat := by
                  rw [Int.natCast_mul, Int.natCast_pow]; rfl
                have hq1_i : ((q1 * 2 ^ (eq1 + 1074).toNat : Nat) : Int) = (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat := by
                  rw [Int.natCast_mul, Int.natCast_pow]; rfl
                have hne_s : sr1 * 2 ^ (er1 + 1074).toNat ≠ q1 * 2 ^ (eq1 + 1074).toNat := by
                  intro h; apply hle1; rw [hsc_sr1, ← hsr_i, ← hq1_i, h]; exact Int.le_refl _
                have hsr1_ge : q1 * 2 ^ (eq1 + 1074).toNat + 2 ^ (eq1 + 1074).toNat ≤ sr1 * 2 ^ (er1 + 1074).toNat := by
                  rcases f64Canonical_lt_next_bound hr1_can hcq1 hq1_gt hne_s with hlo | hhi
                  · exfalso
                    have hle_q1 : sr1 * 2 ^ (er1 + 1074).toNat ≤ q1 * 2 ^ (eq1 + 1074).toNat :=
                      Nat.le_trans hlo (Nat.sub_le _ _)
                    rw [hsc_sr1, ← hsr_i, ← hq1_i] at hle1
                    omega
                  · exact hhi
                have hlog_p : natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) ≤ 114 := by
                  by_cases hl : 115 ≤ natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2)
                  · exfalso
                    have hbd_le := pow_natLog2_le ((p1 <<< (ep1 - ep2).toNat) + p2) (Nat.add_pos_right _ hp2c.2.1)
                    have hpow : 2 ^ 115 ≤ 2 ^ natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
                    have hsh_le60 : 2 ^ (ep1 - ep2).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                    have ha_lt : p1 <<< (ep1 - ep2).toNat < 2 ^ 113 := by
                      rw [Nat.shiftLeft_eq]
                      have hm1 : p1 * 2 ^ (ep1 - ep2).toNat ≤ p1 * 2 ^ 60 := Nat.mul_le_mul_left p1 hsh_le60
                      have hm2 : p1 * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hp1c.2.2 (Nat.pow_pos (by decide : 0 < 2))
                      have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
                      omega
                    have hb_lt : p2 < 2 ^ 113 := by
                      have h53_113 : two53 ≤ 2 ^ 113 := by rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
                      omega
                    have hbd : (p1 <<< (ep1 - ep2).toNat) + p2 < 2 ^ 115 := by
                      have h1 : (p1 <<< (ep1 - ep2).toNat) + p2 < 2 ^ 113 + 2 ^ 113 := Nat.add_lt_add ha_lt hb_lt
                      have h2 : 2 ^ 113 + 2 ^ 113 = 2 ^ 114 := by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
                      have h3 : 2 ^ 114 < 2 ^ 115 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                      exact Nat.lt_trans (Nat.lt_of_lt_of_eq h1 h2) h3
                    exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hbd_le))
                  · omega
                have hlog1 : natLog2 1 = 0 := by decide
                have hexpp : ep2 + (natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
                have hne_q1 : f64Scaled1074 (.finite false q1 eq1) ≠
                    f64Scaled1074 (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) := by
                  intro h; apply hle1; rw [← h]; exact Int.le_refl _
                have hnr := roundRatio_nearest ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2
                  (Nat.add_pos_right _ hp2c.2.1) (by decide) hexpp (.finite false q1 eq1) hcq1 rfl rfl hne_q1
                have hnear := hnr.1
                have hsc_den : scale2Den 1 (ep2 + 1074) = 1 := by
                  unfold scale2Den; simp only [show ep2 + 1074 ≥ 0 by omega, ↓reduceIte]
                have hsc_num : scale2Num ((p1 <<< (ep1 - ep2).toNat) + p2) (ep2 + 1074) =
                    p1 * 2 ^ (ep1 + 1074).toNat + p2 * 2 ^ (ep2 + 1074).toNat := by
                  unfold scale2Num; simp only [show ep2 + 1074 ≥ 0 by omega, ↓reduceIte]
                  have hpow : (ep1 - ep2).toNat + (ep2 + 1074).toNat = (ep1 + 1074).toNat := by omega
                  rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
                rw [hsc_den, hsc_num, Int.natCast_one, Int.mul_one, Int.mul_one, hrc1] at hnear
                have hw_s : f64Scaled1074 (.finite false q1 eq1) = (q1 : Int) * (2 : Int) ^ (eq1 + 1074).toNat := rfl
                rw [hw_s] at hnear
                have hsr_def : f64Scaled1074 (.finite false sr1 er1) = ((sr1 * 2 ^ (er1 + 1074).toNat : Nat) : Int) := hsr_i.symm
                rw [hsr_def, ← hq1_i] at hnear
                have hq2_lt_half : 2 * (q2 * 2 ^ (eq2 + 1074).toNat) < 2 ^ (eq1 + 1074).toNat := by
                  have hm := Nat.mul_lt_mul_of_pos_right hq2c.2.2 (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ (eq2 + 1074).toNat)
                  have hm2 := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2)
                  have hpow : 2 * (two53 * 2 ^ (eq2 + 1074).toNat) ≤ 2 ^ (eq1 + 1074).toNat := by
                    rw [two53_pow_eq, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 53), ← Nat.pow_succ, ← Nat.pow_add]
                    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                  omega
                omega
          · have hr1_eq : roundRatio false ((if ep1 - ep2 > 60 then p1 <<< 56 else p1 <<< (ep1 - ep2).toNat) +
                (if ep1 - ep2 > 60 then 1 else p2)) 1 (if ep1 - ep2 > 60 then ep1 - 56 else ep2) =
                roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2 := by simp [hsh1]
            have hr2_eq : roundRatio false ((if eq1 - eq2 > 60 then q1 <<< 56 else q1 <<< (eq1 - eq2).toNat) +
                (if eq1 - eq2 > 60 then 1 else q2)) 1 (if eq1 - eq2 > 60 then eq1 - 56 else eq2) =
                roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2 := by simp [hsh2]
            dsimp only
            rw [hr1_eq, hr2_eq]
            have hlog_p : natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) ≤ 114 := by
              by_cases hl : 115 ≤ natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2)
              · exfalso
                have hbd_le := pow_natLog2_le ((p1 <<< (ep1 - ep2).toNat) + p2) (Nat.add_pos_right _ hp2c.2.1)
                have hpow : 2 ^ 115 ≤ 2 ^ natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
                have hsh_le60 : 2 ^ (ep1 - ep2).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                have ha_lt : p1 <<< (ep1 - ep2).toNat < 2 ^ 113 := by
                  rw [Nat.shiftLeft_eq]
                  have hm1 : p1 * 2 ^ (ep1 - ep2).toNat ≤ p1 * 2 ^ 60 := Nat.mul_le_mul_left p1 hsh_le60
                  have hm2 : p1 * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hp1c.2.2 (Nat.pow_pos (by decide : 0 < 2))
                  have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
                  omega
                have hb_lt : p2 < 2 ^ 113 := by
                  have h53_113 : two53 ≤ 2 ^ 113 := by rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
                  omega
                have hbd : (p1 <<< (ep1 - ep2).toNat) + p2 < 2 ^ 115 := by
                  have h1 : (p1 <<< (ep1 - ep2).toNat) + p2 < 2 ^ 113 + 2 ^ 113 := Nat.add_lt_add ha_lt hb_lt
                  have h2 : 2 ^ 113 + 2 ^ 113 = 2 ^ 114 := by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
                  have h3 : 2 ^ 114 < 2 ^ 115 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                  exact Nat.lt_trans (Nat.lt_of_lt_of_eq h1 h2) h3
                exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hbd_le))
              · omega
            have hlog_q : natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) ≤ 114 := by
              by_cases hl : 115 ≤ natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2)
              · exfalso
                have hbd_le := pow_natLog2_le ((q1 <<< (eq1 - eq2).toNat) + q2) (Nat.add_pos_right _ hq2c.2.1)
                have hpow : 2 ^ 115 ≤ 2 ^ natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) :=
                  Nat.pow_le_pow_right (by decide : 0 < 2) hl
                have hsh_le60 : 2 ^ (eq1 - eq2).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                have ha_lt : q1 <<< (eq1 - eq2).toNat < 2 ^ 113 := by
                  rw [Nat.shiftLeft_eq]
                  have hm1 : q1 * 2 ^ (eq1 - eq2).toNat ≤ q1 * 2 ^ 60 := Nat.mul_le_mul_left q1 hsh_le60
                  have hm2 : q1 * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hq1c.2.2 (Nat.pow_pos (by decide : 0 < 2))
                  have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
                  omega
                have hb_lt : q2 < 2 ^ 113 := by
                  have h53_113 : two53 ≤ 2 ^ 113 := by rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (by decide)
                  omega
                have hbd : (q1 <<< (eq1 - eq2).toNat) + q2 < 2 ^ 115 := by
                  have h1 : (q1 <<< (eq1 - eq2).toNat) + q2 < 2 ^ 113 + 2 ^ 113 := Nat.add_lt_add ha_lt hb_lt
                  have h2 : 2 ^ 113 + 2 ^ 113 = 2 ^ 114 := by rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
                  have h3 : 2 ^ 114 < 2 ^ 115 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                  exact Nat.lt_trans (Nat.lt_of_lt_of_eq h1 h2) h3
                exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hbd_le))
              · omega
            have hlog1 : natLog2 1 = 0 := by decide
            have hex1 : ep2 + (natLog2 ((p1 <<< (ep1 - ep2).toNat) + p2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
            have hex2 : eq2 + (natLog2 ((q1 <<< (eq1 - eq2).toNat) + q2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
            have hcross := add_cross_of_scaled_le p1 p2 q1 q2 1074 ep1 ep2 eq1 eq2 hge_p hge_q (by omega) (by omega) hp2c.1 hq2c.1 hsum_le
            have hm := roundRatio_mono ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2 ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2
              (by decide) (by decide) hex1 hex2 hcross
            have h1c : f64Canonical (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) = true := by
              rw [← hr1_eq]; exact hp_props.1
            have h2c : f64Canonical (roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2) = true := by
              rw [← hr2_eq]; exact hq_props.1
            have h1f : f64IsFinite (roundRatio false ((p1 <<< (ep1 - ep2).toNat) + p2) 1 ep2) = true := by
              rw [← hr1_eq]; exact hp_props.2.1
            have h2f : f64IsFinite (roundRatio false ((q1 <<< (eq1 - eq2).toNat) + q2) 1 eq2) = true := by
              rw [← hr2_eq]; exact hq_props.2.1
            exact (f64Le_iff_scaled1074 _ _ h1c h2c h1f h2f).mp hm
      have hea1_hi : ea1 ≤ 300 := by simp only [f64ExpLe, decide_eq_true_eq] at he_a1; omega
      have heb1_hi : eb1 ≤ 300 := by simp only [f64ExpLe, decide_eq_true_eq] at he_b1; omega
      have hea2_hi : ea2 ≤ 300 := by simp only [f64ExpLe, decide_eq_true_eq] at he_a2; omega
      have heb2_hi : eb2 ≤ 300 := by simp only [f64ExpLe, decide_eq_true_eq] at he_b2; omega
      have hsa_nat : sa1 * 2 ^ (ea1 + 1074).toNat ≤ sa2 * 2 ^ (ea2 + 1074).toNat := by
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hsca
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using hsca)
      have hsb_nat : sb1 * 2 ^ (eb1 + 1074).toNat ≤ sb2 * 2 ^ (eb2 + 1074).toNat := by
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hscb
        exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using hscb)
      have hff_eq : ∀ sa sb : Nat, ∀ ea eb : Int,
          f64Add (.finite false sa ea) (.finite false sb eb) =
            if ea < eb then
              roundRatio false ((if eb - ea > 60 then sb <<< 56 else sb <<< (eb - ea).toNat) +
                (if eb - ea > 60 then 1 else sa)) 1 (if eb - ea > 60 then eb - 56 else ea)
            else
              roundRatio false ((if ea - eb > 60 then sa <<< 56 else sa <<< (ea - eb).toNat) +
                (if ea - eb > 60 then 1 else sb)) 1 (if ea - eb > 60 then ea - 56 else eb) := by
        intro sa sb ea eb
        by_cases h1 : ea < eb
        · by_cases h2 : eb - ea > 60 <;> simp [f64Add, h1, h2]
        · by_cases h2 : ea - eb > 60 <;> simp [f64Add, h1, h2]
      rw [hff_eq sa1 sb1 ea1 eb1, hff_eq sa2 sb2 ea2 eb2]
      by_cases hlt1 : ea1 < eb1 <;> by_cases hlt2 : ea2 < eb2
      · simp only [hlt1, hlt2, ↓reduceIte]
        exact hfin_aux sb1 sa1 sb2 sa2 eb1 ea1 eb2 ea2 hb1 ha1 hb2 ha2 (by omega) (by omega) heb1_hi heb2_hi (by omega)
      · simp only [hlt1, hlt2, ↓reduceIte]
        exact hfin_aux sb1 sa1 sa2 sb2 eb1 ea1 ea2 eb2 hb1 ha1 ha2 hb2 (by omega) (by omega) heb1_hi hea2_hi (by omega)
      · simp only [hlt1, hlt2, ↓reduceIte]
        exact hfin_aux sa1 sb1 sb2 sa2 ea1 eb1 eb2 ea2 ha1 hb1 hb2 ha2 (by omega) (by omega) hea1_hi heb2_hi (by omega)
      · simp only [hlt1, hlt2, ↓reduceIte]
        exact hfin_aux sa1 sb1 sa2 sb2 ea1 eb1 ea2 eb2 ha1 hb1 ha2 hb2 (by omega) (by omega) hea1_hi hea2_hi (by omega)
    | inf _ => simp [f64IsFinite] at hb1f
    | nan => simp [f64IsFinite] at hb1f
  | inf _ => simp [f64IsFinite] at ha1f
  | nan => simp [f64IsFinite] at ha1f

private theorem div_error_scale_cancel (qS sa sb K : Nat) (ea eb : Int)
    (hsb : 0 < sb) (hca : -(K : Int) ≤ ea) (hcb : -(K : Int) ≤ eb)
    (herr : 2 * two53 * ((qS : Int) * (scale2Den sb (ea - eb + (K : Int)) : Nat) -
        (scale2Num sa (ea - eb + (K : Int)) : Nat)).natAbs ≤
      2 * scale2Num sa (ea - eb + (K : Int)) + two53 * scale2Den sb (ea - eb + (K : Int))) :
    2 * two53 * ((qS : Int) * ((sb * 2 ^ (eb + (K : Int)).toNat : Nat) : Int) -
        ((sa * 2 ^ (ea + (K : Int)).toNat * 2 ^ K : Nat) : Int)).natAbs ≤
      2 * (sa * 2 ^ (ea + (K : Int)).toNat * 2 ^ K) + two53 * (sb * 2 ^ (eb + (K : Int)).toNat) := by
  let sd := scale2Den sb (ea - eb + (K : Int))
  let sn := scale2Num sa (ea - eb + (K : Int))
  let sbP := sb * 2 ^ (eb + (K : Int)).toNat
  let saPK := sa * 2 ^ (ea + (K : Int)).toNat * 2 ^ K
  have hsd_pos : 0 < sd := scale2Den_pos hsb _
  have hid := scale2_div_identity_aux sa sb K ea eb hca hcb
  have hid_i : (sn : Int) * (sbP : Int) = (saPK : Int) * (sd : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hid]
  have heq_abs : (((qS : Int) * (sbP : Int) - (saPK : Int)) * (sd : Int)).natAbs =
      ((qS : Int) * (sd : Int) - (sn : Int)).natAbs * sbP := by
    have hlhs : ((qS : Int) * (sbP : Int) - (saPK : Int)) * (sd : Int) =
        ((qS : Int) * (sd : Int) - (sn : Int)) * (sbP : Int) := by
      calc ((qS : Int) * (sbP : Int) - (saPK : Int)) * (sd : Int)
          = (qS : Int) * (sbP : Int) * (sd : Int) - (saPK : Int) * (sd : Int) := Int.sub_mul _ _ _
        _ = (qS : Int) * (sd : Int) * (sbP : Int) - (sn : Int) * (sbP : Int) := by
            rw [Int.mul_right_comm (qS : Int) (sbP : Int) (sd : Int), ← hid_i]
        _ = ((qS : Int) * (sd : Int) - (sn : Int)) * (sbP : Int) := (Int.sub_mul _ _ _).symm
    rw [hlhs, Int.natAbs_mul, Int.natAbs_natCast]
  have hlhs_nat : ((qS : Int) * (sbP : Int) - (saPK : Int)).natAbs * sd =
      ((qS : Int) * (sd : Int) - (sn : Int)).natAbs * sbP := by
    rw [← Int.natAbs_natCast sd, ← Int.natAbs_mul]
    exact heq_abs
  apply Nat.le_of_mul_le_mul_right _ hsd_pos
  calc 2 * two53 * ((qS : Int) * (sbP : Int) - (saPK : Int)).natAbs * sd
      = 2 * two53 * (((qS : Int) * (sbP : Int) - (saPK : Int)).natAbs * sd) := Nat.mul_assoc _ _ _
    _ = 2 * two53 * (((qS : Int) * (sd : Int) - (sn : Int)).natAbs * sbP) := by rw [hlhs_nat]
    _ = (2 * two53 * ((qS : Int) * (sd : Int) - (sn : Int)).natAbs) * sbP := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 * sn + two53 * sd) * sbP := Nat.mul_le_mul_right sbP herr
    _ = 2 * (sn * sbP) + two53 * (sd * sbP) := by
        rw [Nat.add_mul, Nat.mul_assoc 2 sn sbP, Nat.mul_assoc two53 sd sbP]
    _ = 2 * (saPK * sd) + two53 * (sbP * sd) := by rw [hid, Nat.mul_comm sd sbP]
    _ = (2 * saPK + two53 * sbP) * sd := by
        rw [Nat.add_mul, Nat.mul_assoc 2 saPK sd, Nat.mul_assoc two53 sbP sd]

private theorem mul_error_scale_cancel (pS sa sb K : Nat) (ea eb : Int)
    (hca : -(K : Int) ≤ ea) (hcb : -(K : Int) ≤ eb)
    (herr : 2 * two53 * ((pS : Int) * (scale2Den 1 (ea + eb + (K : Int)) : Nat) -
        (scale2Num (sa * sb) (ea + eb + (K : Int)) : Nat)).natAbs ≤
      2 * scale2Num (sa * sb) (ea + eb + (K : Int)) + two53 * scale2Den 1 (ea + eb + (K : Int))) :
    2 * two53 * ((pS : Int) * ((2 ^ K : Nat) : Int) -
        (((sa * 2 ^ (ea + (K : Int)).toNat) * (sb * 2 ^ (eb + (K : Int)).toNat) : Nat) : Int)).natAbs ≤
      2 * ((sa * 2 ^ (ea + (K : Int)).toNat) * (sb * 2 ^ (eb + (K : Int)).toNat)) + two53 * 2 ^ K := by
  let sd := scale2Den 1 (ea + eb + (K : Int))
  let sn := scale2Num (sa * sb) (ea + eb + (K : Int))
  let prod := (sa * 2 ^ (ea + (K : Int)).toNat) * (sb * 2 ^ (eb + (K : Int)).toNat)
  let pK := 2 ^ K
  have hsd_pos : 0 < sd := scale2Den_pos (by decide : 0 < 1) _
  have hid := scale2_mul_identity_aux sa sb K ea eb hca hcb
  have hid_i : (sn : Int) * (pK : Int) = (prod : Int) * (sd : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hid]
  have heq_abs : (((pS : Int) * (pK : Int) - (prod : Int)) * (sd : Int)).natAbs =
      ((pS : Int) * (sd : Int) - (sn : Int)).natAbs * pK := by
    have hlhs : ((pS : Int) * (pK : Int) - (prod : Int)) * (sd : Int) =
        ((pS : Int) * (sd : Int) - (sn : Int)) * (pK : Int) := by
      calc ((pS : Int) * (pK : Int) - (prod : Int)) * (sd : Int)
          = (pS : Int) * (pK : Int) * (sd : Int) - (prod : Int) * (sd : Int) := Int.sub_mul _ _ _
        _ = (pS : Int) * (sd : Int) * (pK : Int) - (sn : Int) * (pK : Int) := by
            rw [Int.mul_right_comm (pS : Int) (pK : Int) (sd : Int), ← hid_i]
        _ = ((pS : Int) * (sd : Int) - (sn : Int)) * (pK : Int) := (Int.sub_mul _ _ _).symm
    rw [hlhs, Int.natAbs_mul, Int.natAbs_natCast]
  have hlhs_nat : ((pS : Int) * (pK : Int) - (prod : Int)).natAbs * sd =
      ((pS : Int) * (sd : Int) - (sn : Int)).natAbs * pK := by
    rw [← Int.natAbs_natCast sd, ← Int.natAbs_mul]
    exact heq_abs
  apply Nat.le_of_mul_le_mul_right _ hsd_pos
  calc 2 * two53 * ((pS : Int) * (pK : Int) - (prod : Int)).natAbs * sd
      = 2 * two53 * (((pS : Int) * (pK : Int) - (prod : Int)).natAbs * sd) := Nat.mul_assoc _ _ _
    _ = 2 * two53 * (((pS : Int) * (sd : Int) - (sn : Int)).natAbs * pK) := by rw [hlhs_nat]
    _ = (2 * two53 * ((pS : Int) * (sd : Int) - (sn : Int)).natAbs) * pK := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 * sn + two53 * sd) * pK := Nat.mul_le_mul_right pK herr
    _ = 2 * (sn * pK) + two53 * (sd * pK) := by
        rw [Nat.add_mul, Nat.mul_assoc 2 sn pK, Nat.mul_assoc two53 sd pK]
    _ = 2 * (prod * sd) + two53 * (pK * sd) := by rw [hid, Nat.mul_comm sd pK]
    _ = (2 * prod + two53 * pK) * sd := by
        rw [Nat.add_mul, Nat.mul_assoc 2 prod sd, Nat.mul_assoc two53 pK sd]

theorem f64Div_nonneg_scaled1074_error (a b : F64)
    (ha : f64Canonical a = true) (hea : f64ExpLe 500 a = true) (hna : f64IsNonNeg a = true)
    (sb : Nat) (eb : Int) (hb_eq : b = .finite false sb eb) (hb : f64Canonical b = true)
    (hsb : two52 ≤ sb) (heb_lo : -100 ≤ eb) (heb_hi : eb ≤ 500) :
    f64Canonical (f64Div a b) = true ∧
    f64IsFinite (f64Div a b) = true ∧
    f64IsNonNeg (f64Div a b) = true ∧
    2 * two53 * (f64Scaled1074 (f64Div a b) * f64Scaled1074 b - f64Scaled1074 a * (2 : Int) ^ 1074).natAbs ≤
      2 * (f64Scaled1074 a * (2 : Int) ^ 1074).natAbs + two53 * (f64Scaled1074 b).natAbs := by
  subst hb_eq
  have hlogb : 52 ≤ natLog2 sb := by
    by_cases hl : natLog2 sb < 52
    · exfalso; have := lt_pow_succ_natLog2 sb
      have hpow : 2 ^ (natLog2 sb + 1) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      rw [← two52_pow_eq] at hpow; omega
    · omega
  have hsb_pos : 0 < sb := by
    have h252 : 0 < two52 := by decide
    omega
  cases a with
  | zero na =>
    have hres : f64Div (.zero na) (.finite false sb eb) = .zero (na != false) := rfl
    rw [hres]
    have hsc0 : f64Scaled1074 (.zero (na != false)) = 0 := by cases na <;> rfl
    have hsca0 : f64Scaled1074 (.zero na) = 0 := by cases na <;> rfl
    refine ⟨by cases na <;> decide, by cases na <;> rfl, by cases na <;> rfl, ?_⟩
    rw [hsc0, hsca0, Int.zero_mul, Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
    exact Nat.zero_le _
  | finite na sa ea =>
    have hna : na = false := by simpa [f64IsNonNeg] using hna
    subst hna
    have hres : f64Div (.finite false sa ea) (.finite false sb eb) = roundRatio false sa sb (ea - eb) := rfl
    rw [hres]
    have hea' : 0 < sa ∧ sa < two53 ∧ ea ≤ 500 := by simpa [f64ExpLe] using hea
    have hcan_a : -1074 ≤ ea := by
      simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha; omega
    have hloga : natLog2 sa ≤ 52 := by
      by_cases hl : 53 ≤ natLog2 sa
      · exfalso; have := pow_natLog2_le sa hea'.1
        have hpow : 2 ^ 53 ≤ 2 ^ natLog2 sa := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        rw [← two53_pow_eq] at hpow; omega
      · omega
    have hex : (ea - eb) + (natLog2 sa : Int) - (natLog2 sb : Int) - 51 ≤ 971 := by omega
    have herr := roundRatio_scaled1074_error sa sb (ea - eb) hsb_pos hex
    refine ⟨herr.2.2.1, herr.1, herr.2.1, ?_⟩
    have hq_nn : 0 ≤ f64Scaled1074 (roundRatio false sa sb (ea - eb)) := f64Scaled1074_nonneg _ herr.2.1
    let qS := (f64Scaled1074 (roundRatio false sa sb (ea - eb))).toNat
    have hq_eq : f64Scaled1074 (roundRatio false sa sb (ea - eb)) = (qS : Int) := (Int.toNat_of_nonneg hq_nn).symm
    have hcan := div_error_scale_cancel qS sa sb 1074 ea eb hsb_pos hcan_a (by omega) (by rw [← hq_eq]; exact herr.2.2.2)
    have h1 : f64Scaled1074 (.finite false sb eb) = ((sb * 2 ^ (eb + (1074 : Nat)).toNat : Nat) : Int) := by
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    have h2 : f64Scaled1074 (.finite false sa ea) * (2 : Int) ^ 1074 =
        ((sa * 2 ^ (ea + (1074 : Nat)).toNat * 2 ^ 1074 : Nat) : Int) := by
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    rw [hq_eq, h1, h2, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcan
  | inf _ => simp [f64ExpLe] at hea
  | nan => simp [f64ExpLe] at hea

theorem f64Mul_nonneg_scaled1074_error (a b : F64)
    (ha : f64Canonical a = true) (hb : f64Canonical b = true)
    (hea : f64ExpLe 300 a = true) (heb : f64ExpLe 300 b = true)
    (hna : f64IsNonNeg a = true) (hnb : f64IsNonNeg b = true) :
    f64Canonical (f64Mul a b) = true ∧
    f64IsFinite (f64Mul a b) = true ∧
    f64IsNonNeg (f64Mul a b) = true ∧
    2 * two53 * (f64Scaled1074 (f64Mul a b) * (2 : Int) ^ 1074 - f64Scaled1074 a * f64Scaled1074 b).natAbs ≤
      2 * (f64Scaled1074 a * f64Scaled1074 b).natAbs + two53 * 2 ^ 1074 := by
  have hm_can := f64Mul_canonical a b
  have hm_fin := f64ExpLe_isFinite (f64Mul_expLe a b 300 300 hea heb (by omega) (by omega))
  have hm_nn := f64Mul_nonneg_finite a b hna hnb (f64ExpLe_isFinite hea) (f64ExpLe_isFinite heb)
  refine ⟨hm_can, hm_fin, hm_nn, ?_⟩
  cases a with
  | zero na =>
    cases b with
    | zero nb =>
      simp only [f64Mul, f64Scaled1074, Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
      exact Nat.zero_le _
    | finite nb sb eb =>
      simp only [f64Mul, f64Scaled1074, Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
      exact Nat.zero_le _
    | inf _ => simp [f64ExpLe] at heb
    | nan => simp [f64ExpLe] at heb
  | finite na sa ea =>
    have hna' : na = false := by simpa [f64IsNonNeg] using hna
    subst hna'
    cases b with
    | zero nb =>
      simp only [f64Mul, f64Scaled1074, Int.mul_zero, Int.zero_mul, Int.sub_self, Int.natAbs_zero, Nat.mul_zero]
      exact Nat.zero_le _
    | finite nb sb eb =>
      have hnb' : nb = false := by simpa [f64IsNonNeg] using hnb
      subst hnb'
      have hea' : 0 < sa ∧ sa < two53 ∧ ea ≤ 300 := by simpa [f64ExpLe] using hea
      have heb' : 0 < sb ∧ sb < two53 ∧ eb ≤ 300 := by simpa [f64ExpLe] using heb
      have hcan_a : -1074 ≤ ea := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha; omega
      have hcan_b : -1074 ≤ eb := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb; omega
      have hlog : natLog2 (sa * sb) ≤ 105 := by
        by_cases hl : 106 ≤ natLog2 (sa * sb)
        · exfalso
          have := pow_natLog2_le (sa * sb) (Nat.mul_pos hea'.1 heb'.1)
          have hpow : 2 ^ 106 ≤ 2 ^ natLog2 (sa * sb) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
          have hprod : sa * sb < two53 * two53 :=
            Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hea'.2.1 heb'.1) (Nat.mul_le_mul_left two53 (Nat.le_of_lt heb'.2.1))
          have h2106 : two53 * two53 = 2 ^ 106 := by rw [two53_pow_eq, ← Nat.pow_add]
          omega
        · omega
      have hlog1 : natLog2 1 = 0 := by decide
      have hex : (ea + eb) + (natLog2 (sa * sb) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
      have herr := roundRatio_scaled1074_error (sa * sb) 1 (ea + eb) (by decide) hex
      have hres_eq : f64Mul (.finite false sa ea) (.finite false sb eb) = roundRatio false (sa * sb) 1 (ea + eb) := rfl
      rw [hres_eq]
      rw [hres_eq] at hm_nn
      let pS := (f64Scaled1074 (roundRatio false (sa * sb) 1 (ea + eb))).toNat
      have hp_eq : f64Scaled1074 (roundRatio false (sa * sb) 1 (ea + eb)) = (pS : Int) :=
        (Int.toNat_of_nonneg (f64Scaled1074_nonneg _ hm_nn)).symm
      have hcan := mul_error_scale_cancel pS sa sb 1074 ea eb hcan_a hcan_b (by rw [← hp_eq]; exact herr.2.2.2)
      have h1 : f64Scaled1074 (.finite false sa ea) * f64Scaled1074 (.finite false sb eb) =
          (((sa * 2 ^ (ea + (1074 : Nat)).toNat) * (sb * 2 ^ (eb + (1074 : Nat)).toNat) : Nat) : Int) := by
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
      rw [hp_eq, h1, Int.natAbs_natCast]
      have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by
        rw [Int.natCast_pow]; rfl
      rw [← hpowK 1074]
      exact hcan
    | inf _ => simp [f64ExpLe] at heb
    | nan => simp [f64ExpLe] at heb
  | inf _ => simp [f64ExpLe] at hea
  | nan => simp [f64ExpLe] at hea

private theorem f64One_expLe0 : f64ExpLe 0 f64One = true := by decide

private theorem neg_nonpos_of_nonneg (k : Int) (h : 0 ≤ k) : -k ≤ 0 := by omega

private theorem f64Scaled1074_neg_finite (sx : Nat) (ex : Int) :
    f64Scaled1074 (.finite true sx ex) ≤ 0 := by
  simp only [f64Scaled1074, ↓reduceIte]
  rw [Int.neg_mul]
  have h0 : (0 : Int) ≤ (sx : Int) * (2 : Int) ^ (ex + 1074).toNat :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2))
  omega

private theorem f64Sub_pp_unfold (sa sb : Nat) (ea eb : Int) :
    f64Sub (.finite false sa ea) (.finite false sb eb) =
      let (na', sa', ea', nb', sb', eb') :=
        if ea < eb then (true, sb, eb, false, sa, ea) else (false, sa, ea, true, sb, eb)
      let shift := ea' - eb'
      let (baseE, va, vb) :=
        if shift > 60 then (ea' - 56, sa' <<< 56, 1)
        else (eb', sa' <<< shift.toNat, sb')
      if va == vb then f64Zero
      else if va > vb then roundRatio na' (va - vb) 1 baseE
      else roundRatio nb' (vb - va) 1 baseE := by
  dsimp only [f64Sub, f64Neg, f64Add]
  by_cases h : ea < eb
  · simp [h]
  · simp [h]

private theorem roundRatio_sub_ulp_one (sa : Nat) (ea : Int)
    (hca : f64Canonical (.finite false sa ea) = true)
    (hea_gt : -1018 ≤ ea) (hea_hi : ea ≤ 300) :
    f64Scaled1074 (roundRatio false ((sa <<< 56) - 1) 1 (ea - 56)) =
      (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := by
  have ⟨hsa_lo, hsa_hi, _⟩ := f64Canonical_normal_sig hca (by omega)
  have hshl : sa <<< 56 = sa * 2 ^ 56 := by rw [Nat.shiftLeft_eq]
  have h1le_sa : 1 ≤ sa := Nat.le_trans (by decide : 1 ≤ two52) hsa_lo
  have h2_56 : 1 < 2 ^ 56 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 0 < 56)
  have h1_lt_mul : 1 < sa * 2 ^ 56 := Nat.lt_of_lt_of_le h2_56 (Nat.le_mul_of_pos_left _ h1le_sa)
  have hnum_pos : 0 < (sa <<< 56) - 1 := by
    rw [hshl]; exact Nat.sub_pos_of_lt h1_lt_mul
  have hlog : natLog2 ((sa <<< 56) - 1) ≤ 109 := by
    by_cases hl : 110 ≤ natLog2 ((sa <<< 56) - 1)
    · exfalso
      have hle_bd := pow_natLog2_le ((sa <<< 56) - 1) hnum_pos
      have hpow : 2 ^ 110 ≤ 2 ^ natLog2 ((sa <<< 56) - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      have hbd : (sa <<< 56) - 1 < 2 ^ 110 := by
        rw [hshl]
        have h2109 : two53 * 2 ^ 56 = 2 ^ 109 := by rw [two53_pow_eq, ← Nat.pow_add]
        have hlt1 : sa * 2 ^ 56 < 2 ^ 109 := by
          rw [← h2109]
          exact Nat.mul_lt_mul_of_pos_right hsa_hi (Nat.pow_pos (by decide : 0 < 2))
        have hlt2 : 2 ^ 109 < 2 ^ 110 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
        exact Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1) hlt2
      exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans hpow hle_bd))
    · omega
  have hlog1 : natLog2 1 = 0 := by decide
  have hexp : (ea - 56) + (natLog2 ((sa <<< 56) - 1) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
  let res := roundRatio false ((sa <<< 56) - 1) 1 (ea - 56)
  have herr := roundRatio_scaled1074_error ((sa <<< 56) - 1) 1 (ea - 56) (by decide) hexp
  have hw_sc : f64Scaled1074 (.finite false sa ea) = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := rfl
  by_cases heq : f64Scaled1074 res = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat
  · exact heq
  · exfalso
    have hnr := roundRatio_nearest ((sa <<< 56) - 1) 1 (ea - 56) hnum_pos (by decide) hexp
      (.finite false sa ea) hca rfl rfl (fun h => heq h.symm)
    have hsc_den : scale2Den 1 ((ea - 56) + 1074) = 1 := by
      unfold scale2Den
      have hge : (ea - 56) + 1074 ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
    have hsc_num : scale2Num ((sa <<< 56) - 1) ((ea - 56) + 1074) =
        sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat := by
      unfold scale2Num
      have hge : (ea - 56) + 1074 ≥ 0 := by omega
      simp only [hge, ↓reduceIte]
      have hpow56 : 56 + ((ea - 56) + 1074).toNat = (ea + 1074).toNat := by omega
      rw [Nat.sub_mul, Nat.one_mul, hshl, Nat.mul_assoc, ← Nat.pow_add, hpow56]
    have h1le_w : 2 ^ (ea - 56 + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat := by
      have hm := Nat.mul_le_mul_left sa (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (ea - 56 + 1074).toNat ≤ (ea + 1074).toNat))
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ h1le_sa) hm
    have hnear := hnr.1
    dsimp only [res] at heq herr
    rw [hsc_num, hsc_den, Int.natCast_one, Int.mul_one, Int.mul_one, hw_sc] at hnear
    have hpow_half : 2 * 2 ^ (ea - 56 + 1074).toNat < 2 ^ (ea - 1 + 1074).toNat := by
      have h1 : 2 * 2 ^ (ea - 56 + 1074).toNat = 2 ^ ((ea - 56 + 1074).toNat + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h1]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have hpow_le : 2 ^ (ea - 1 + 1074).toNat ≤ 2 ^ (ea + 1074).toNat :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hcast_w : ((sa * 2 ^ (ea + 1074).toNat : Nat) : Int) = (sa : Int) * (2 : Int) ^ (ea + 1074).toNat := by
      rw [Int.natCast_mul, Int.natCast_pow]; rfl
    have hw_err : ((sa : Int) * (2 : Int) ^ (ea + 1074).toNat -
        ((sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat : Nat) : Int)).natAbs =
        2 ^ (ea - 56 + 1074).toNat := by
      rw [Int.ofNat_sub h1le_w, hcast_w]
      omega
    rw [hw_err] at hnear
    cases hrc : roundRatio false ((sa <<< 56) - 1) 1 (ea - 56) with
    | zero _ =>
      have hres_sc : f64Scaled1074 (roundRatio false ((sa <<< 56) - 1) 1 (ea - 56)) = 0 := by
        simp [hrc, f64Scaled1074]
      rw [hres_sc, Int.ofNat_sub h1le_w, hcast_w] at hnear
      have hzero_le : 2 ^ (ea - 1 + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat :=
        Nat.le_trans hpow_le (Nat.le_mul_of_pos_left _ h1le_sa)
      omega
    | finite nres sres eres =>
      have hnres_f : nres = false := by
        have h21 := herr.2.1; rw [hrc] at h21; simpa [f64IsNonNeg] using h21
      subst hnres_f
      have hc_res : f64Canonical (.finite false sres eres) = true := by rw [← hrc]; exact herr.2.2.1
      have hne_nat : sres * 2 ^ (eres + 1074).toNat ≠ sa * 2 ^ (ea + 1074).toNat := by
        intro h
        apply heq
        rw [hrc]
        simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
        have h1 : (sres : Int) * (2 : Int) ^ (eres + 1074).toNat = ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
          rw [Int.natCast_mul, Int.natCast_pow]; rfl
        rw [h1, h, hcast_w]
      have hres_sc : f64Scaled1074 (roundRatio false ((sa <<< 56) - 1) 1 (ea - 56)) =
          ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
        rw [hrc]; simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
      rcases f64Canonical_lt_next_bound hc_res hca (by omega) hne_nat with hlow | hhi
      · have hzero_le : 2 ^ (ea - 1 + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat :=
          Nat.le_trans hpow_le (Nat.le_mul_of_pos_left _ h1le_sa)
        have hle_t : sres * 2 ^ (eres + 1074).toNat ≤ sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat := by
          omega
        have hsub : ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) -
            ((sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat : Nat) : Int) =
            -((sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat - sres * 2 ^ (eres + 1074).toNat : Nat) : Int) := by
          rw [Int.ofNat_sub hle_t]; omega
        rw [hres_sc, hsub, Int.natAbs_neg, Int.natAbs_natCast] at hnear
        omega
      · have hgt_t : sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat ≤ sres * 2 ^ (eres + 1074).toNat := by
          omega
        have hsub : ((sres * 2 ^ (eres + 1074).toNat : Nat) : Int) -
            ((sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat : Nat) : Int) =
            ((sres * 2 ^ (eres + 1074).toNat - (sa * 2 ^ (ea + 1074).toNat - 2 ^ (ea - 56 + 1074).toNat) : Nat) : Int) :=
          (Int.ofNat_sub hgt_t).symm
        rw [hres_sc, hsub, Int.natAbs_natCast] at hnear
        omega
    | inf _ => have h1 := herr.1; rw [hrc] at h1; simp [f64IsFinite] at h1
    | nan => have h1 := herr.1; rw [hrc] at h1; simp [f64IsFinite] at h1

private theorem f64Sub_one_tiny_scaled1074 :
    f64Scaled1074 (roundRatio false ((two52 <<< 56) - 1) 1 (-108)) = (2 : Int) ^ 1074 := by
  have h1 := roundRatio_sub_ulp_one two52 (-52) f64One_canonical (by omega) (by omega)
  have h2 : (two52 : Int) * (2 : Int) ^ (-52 + 1074 : Int).toNat = (2 : Int) ^ 1074 := by
    change f64Scaled1074 f64One = (2 : Int) ^ 1074
    exact f64One_scaled1074
  exact h1.trans h2

theorem f64Clamp_one_sub_nonpos (x : F64)
    (hx : f64Canonical x = true) (hex : f64ExpLe 100 x = true)
    (hnp : f64Scaled1074 x ≤ 0) :
    f64Scaled1074 (f64Clamp (f64Sub f64One x) f64Zero f64One) = (2 : Int) ^ 1074 := by
  have hxf := f64ExpLe_isFinite hex
  have hc_sub : f64Canonical (f64Sub f64One x) = true := f64Sub_canonical f64One x f64One_canonical hx
  have hf_sub : f64IsFinite (f64Sub f64One x) = true :=
    f64ExpLe_isFinite (f64Sub_expLe f64One x 0 100 f64One_expLe0 hex (by omega) (by omega))
  rw [f64Clamp_zero_one_scaled1074 _ hc_sub hf_sub]
  have hge1 : (2 : Int) ^ 1074 ≤ f64Scaled1074 (f64Sub f64One x) := by
    cases x with
    | zero na =>
      have heq : f64Sub f64One (.zero na) = f64One := by
        simp [f64Sub, f64Neg, f64Add, f64One]
      rw [heq, f64One_scaled1074]; exact Int.le_refl _
    | finite na sx ex =>
      have hna : na = true := by
        by_cases h : na = true
        · exact h
        · exfalso
          have hnf : na = false := by
            cases na
            · rfl
            · exact absurd rfl h
          subst hnf
          have hpos := f64Scaled1074_pos_of_nonneg_finite hx
          omega
      subst hna
      have hneg_can : f64Canonical (.finite false sx ex) = true := by
        simpa [f64Canonical] using hx
      have hneg_exp : f64ExpLe 300 (.finite false sx ex) = true := by
        have h : f64ExpLe 100 (.finite false sx ex) = true := by simpa [f64ExpLe] using hex
        exact f64ExpLe_mono (by omega) h
      have hadd := f64Add_nonneg_props f64One (.finite false sx ex) f64One_canonical hneg_can
        (f64ExpLe_mono (by omega) f64One_expLe0) hneg_exp rfl rfl
      have hsub_eq : f64Sub f64One (.finite true sx ex) = f64Add f64One (.finite false sx ex) := rfl
      rw [hsub_eq, ← f64One_scaled1074]
      exact hadd.2.2.2.1
    | inf _ => simp [f64IsFinite] at hxf
    | nan => simp [f64IsFinite] at hxf
  have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
  generalize (2 : Int) ^ 1074 = P at hp1074 hge1 ⊢
  omega

theorem f64Clamp_one_sub_ge_one (x : F64)
    (hx : f64Canonical x = true) (hex : f64ExpLe 100 x = true)
    (hge : (2 : Int) ^ 1074 ≤ f64Scaled1074 x) :
    f64Scaled1074 (f64Clamp (f64Sub f64One x) f64Zero f64One) = 0 := by
  have hxf := f64ExpLe_isFinite hex
  have hc_sub : f64Canonical (f64Sub f64One x) = true := f64Sub_canonical f64One x f64One_canonical hx
  have hf_sub : f64IsFinite (f64Sub f64One x) = true :=
    f64ExpLe_isFinite (f64Sub_expLe f64One x 0 100 f64One_expLe0 hex (by omega) (by omega))
  rw [f64Clamp_zero_one_scaled1074 _ hc_sub hf_sub]
  have hnp : f64Scaled1074 (f64Sub f64One x) ≤ 0 := by
    have hp_pos : (0 : Int) < (2 : Int) ^ 1074 := Int.pow_pos (by omega : (0 : Int) < 2)
    cases x with
    | zero na =>
      rw [show f64Scaled1074 (.zero na) = 0 from rfl] at hge
      generalize (2 : Int) ^ 1074 = P at hp_pos hge
      omega
    | finite na sx ex =>
      have hna : na = false := by
        by_cases h : na = false
        · exact h
        · exfalso
          have ht : na = true := by
            cases na
            · exact absurd rfl h
            · rfl
          subst ht
          have hn := f64Scaled1074_neg_finite sx ex
          generalize (2 : Int) ^ 1074 = P at hp_pos hge hn
          omega
      subst hna
      have hex' : 0 < sx ∧ sx < two53 ∧ ex ≤ 100 := by simpa [f64ExpLe] using hex
      have h252_lt : two52 < two53 := by decide
      have h252_pos : 0 < two52 := by decide
      have hcan' : -1074 ≤ ex := by
        simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
        rcases hx with ⟨⟨⟨_, _⟩, h3⟩, _⟩ | ⟨⟨_, _⟩, h3⟩ <;> omega
      have hsc_nat : two52 * 2 ^ (-52 + 1074 : Int).toNat ≤ sx * 2 ^ (ex + 1074).toNat := by
        have h1 : f64Scaled1074 f64One = ((two52 * 2 ^ (-52 + 1074 : Int).toNat : Nat) : Int) := by
          simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
        have h2 : f64Scaled1074 (.finite false sx ex) = ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) := by
          simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
        rw [← f64One_scaled1074, h1] at hge
        rw [h2] at hge
        exact Int.ofNat_le.mp hge
      have hex_ge : -52 ≤ ex := by
        by_cases h : -52 ≤ ex
        · exact h
        · exfalso
          have h1 : sx * 2 ^ (ex + 1074).toNat < two53 * 2 ^ (ex + 1074).toNat :=
            Nat.mul_lt_mul_of_pos_right hex'.2.1 (Nat.pow_pos (by decide : 0 < 2))
          have h2 : two53 * 2 ^ (ex + 1074).toNat ≤ two52 * 2 ^ (-52 + 1074 : Int).toNat := by
            rw [two53_pow_eq, two52_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
            exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
      by_cases hex_eq : ex = -52
      · subst hex_eq
        have hsx_ge : two52 ≤ sx := Nat.le_of_mul_le_mul_right hsc_nat (Nat.pow_pos (by decide : 0 < 2))
        have hlt_f : ¬((-52 : Int) < -52) := by omega
        have hsh_f : ¬((-52 : Int) - -52 > 60) := by omega
        by_cases hsame : two52 = sx
        · subst hsame
          have hsub_z : f64Sub f64One (.finite false two52 (-52)) = f64Zero := by
            show f64Sub (.finite false two52 (-52)) (.finite false two52 (-52)) = f64Zero
            rw [f64Sub_pp_unfold]
            have hsh0 : ((-52 : Int) - -52).toNat = 0 := by omega
            have hshl0 : two52 <<< 0 = two52 := by rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
            simp only [hlt_f, ↓reduceIte, hsh_f, hsh0, hshl0, beq_self_eq_true]
          rw [hsub_z]; simp [f64Zero, f64Scaled1074]
        · have hsx_gt : two52 < sx := by omega
          have hneq : (two52 == sx) = false := by
            cases h : (two52 == sx) <;> first | rfl | (rw [beq_iff_eq] at h; exact absurd h hsame)
          have hng : ¬(two52 > sx) := by omega
          have hsub_eq : f64Sub f64One (.finite false sx (-52)) = roundRatio true (sx - two52) 1 (-52) := by
            show f64Sub (.finite false two52 (-52)) (.finite false sx (-52)) = _
            rw [f64Sub_pp_unfold]
            have hsh0 : ((-52 : Int) - -52).toNat = 0 := by omega
            have hshl0 : two52 <<< 0 = two52 := by rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]
            simp only [hlt_f, ↓reduceIte, hsh_f, hsh0, hshl0, hneq, Bool.false_eq_true, hng]
          rw [hsub_eq, roundRatio_neg, f64Neg_scaled1074]
          have hlog : natLog2 (sx - two52) ≤ 52 := by
            by_cases hl : 53 ≤ natLog2 (sx - two52)
            · exfalso
              have h1 := pow_natLog2_le (sx - two52) (by omega)
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
              rw [← two53_pow_eq] at h2; omega
            · omega
          have hlog1 : natLog2 1 = 0 := by decide
          have herr := roundRatio_scaled1074_error (sx - two52) 1 (-52) (by decide) (by omega)
          have hnn := f64Scaled1074_nonneg _ herr.2.1
          exact neg_nonpos_of_nonneg _ hnn
      · have hex_gt : -52 < ex := by omega
        have hsx_lo : two52 ≤ sx := (f64Canonical_normal_sig hx (by omega)).1
        by_cases hsh60 : ex - -52 > 60
        · have hsub_eq : f64Sub f64One (.finite false sx ex) = roundRatio true ((sx <<< 56) - 1) 1 (ex - 56) := by
            show f64Sub (.finite false two52 (-52)) (.finite false sx ex) = _
            rw [f64Sub_pp_unfold]
            have h1_lt : 1 < sx <<< 56 := by
              rw [Nat.shiftLeft_eq]
              have h1le_sx : 1 ≤ sx := Nat.le_trans (by decide : 1 ≤ two52) hsx_lo
              have h256 : 1 < 2 ^ 56 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 0 < 56)
              exact Nat.lt_of_lt_of_le h256 (Nat.le_mul_of_pos_left _ h1le_sx)
            have hne_1 : (sx <<< 56 == 1) = false := by
              cases h : (sx <<< 56 == 1) <;> first | rfl | (rw [beq_iff_eq] at h; omega)
            simp only [hex_gt, hsh60, ↓reduceIte, hne_1, Bool.false_eq_true, h1_lt]
          rw [hsub_eq, roundRatio_neg, f64Neg_scaled1074]
          have hpos_num : 0 < (sx <<< 56) - 1 := by
            rw [Nat.shiftLeft_eq]
            have h1le_sx : 1 ≤ sx := Nat.le_trans (by decide : 1 ≤ two52) hsx_lo
            have h256 : 1 < 2 ^ 56 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 0 < 56)
            exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le h256 (Nat.le_mul_of_pos_left _ h1le_sx))
          have hlog : natLog2 ((sx <<< 56) - 1) ≤ 109 := by
            by_cases hl : 110 ≤ natLog2 ((sx <<< 56) - 1)
            · exfalso
              have h1 := pow_natLog2_le ((sx <<< 56) - 1) hpos_num
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
              rw [Nat.shiftLeft_eq] at h1 h2
              have h2109 : two53 * 2 ^ 56 = 2 ^ 109 := by rw [two53_pow_eq, ← Nat.pow_add]
              have hlt1 : sx * 2 ^ 56 < 2 ^ 109 := by
                rw [← h2109]; exact Nat.mul_lt_mul_of_pos_right hex'.2.1 (Nat.pow_pos (by decide : 0 < 2))
              have hlt2 : 2 ^ 109 < 2 ^ 110 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
              have h110 : sx * 2 ^ 56 - 1 < 2 ^ 110 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1) hlt2
              exact absurd h110 (Nat.not_lt.mpr (Nat.le_trans h2 h1))
            · omega
          have hlog1 : natLog2 1 = 0 := by decide
          have herr := roundRatio_scaled1074_error ((sx <<< 56) - 1) 1 (ex - 56) (by decide) (by omega)
          have hnn := f64Scaled1074_nonneg _ herr.2.1
          omega
        · have hsh_le : ex - -52 ≤ 60 := by omega
          have hgt_vb : two52 < sx <<< (ex - -52).toNat := by
            rw [Nat.shiftLeft_eq]
            have hge2 : 2 ≤ 2 ^ (ex - -52).toNat := by
              have : 2 ^ 1 ≤ 2 ^ (ex - -52).toNat := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              simpa using this
            have hm := Nat.mul_le_mul hsx_lo hge2
            omega
          have hne_vb : (sx <<< (ex - -52).toNat == two52) = false := by
            cases h : (sx <<< (ex - -52).toNat == two52) <;> first | rfl | (rw [beq_iff_eq] at h; omega)
          have hsub_eq : f64Sub f64One (.finite false sx ex) = roundRatio true ((sx <<< (ex - -52).toNat) - two52) 1 (-52) := by
            show f64Sub (.finite false two52 (-52)) (.finite false sx ex) = _
            rw [f64Sub_pp_unfold]
            simp only [hex_gt, hsh60, ↓reduceIte, hne_vb, Bool.false_eq_true, hgt_vb]
          rw [hsub_eq, roundRatio_neg, f64Neg_scaled1074]
          have hlog : natLog2 ((sx <<< (ex - -52).toNat) - two52) ≤ 113 := by
            by_cases hl : 114 ≤ natLog2 ((sx <<< (ex - -52).toNat) - two52)
            · exfalso
              have h1 := pow_natLog2_le ((sx <<< (ex - -52).toNat) - two52) (by omega)
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
              rw [Nat.shiftLeft_eq] at h1 h2
              have hpow60 : 2 ^ (ex - -52).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have hm1 : sx * 2 ^ (ex - -52).toNat ≤ sx * 2 ^ 60 := Nat.mul_le_mul_left sx hpow60
              have hm2 : sx * 2 ^ 60 < two53 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_right hex'.2.1 (Nat.pow_pos (by decide : 0 < 2))
              have h113 : two53 * 2 ^ 60 = 2 ^ 113 := by rw [two53_pow_eq, ← Nat.pow_add]
              have hlt : 2 ^ 113 < 2 ^ 114 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
              have hbd : sx * 2 ^ (ex - -52).toNat - two52 < 2 ^ 114 :=
                Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hm1 (by rw [← h113]; exact hm2))) hlt
              exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans h2 h1))
            · omega
          have hlog1 : natLog2 1 = 0 := by decide
          have herr := roundRatio_scaled1074_error ((sx <<< (ex - -52).toNat) - two52) 1 (-52) (by decide) (by omega)
          have hnn := f64Scaled1074_nonneg _ herr.2.1
          exact neg_nonpos_of_nonneg _ hnn
    | inf _ => simp [f64IsFinite] at hxf
    | nan => simp [f64IsFinite] at hxf
  have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
  generalize (2 : Int) ^ 1074 = P at hp1074 hnp ⊢
  omega

private theorem f64Clamp_one_sub_mid_eq (sx : Nat) (ex : Int)
    (hx : f64Canonical (.finite false sx ex) = true)
    (hlt1 : f64Scaled1074 (.finite false sx ex) < (2 : Int) ^ 1074) :
    ex ≤ -53 ∧
    (ex < -112 → f64Scaled1074 (f64Clamp (f64Sub f64One (.finite false sx ex)) f64Zero f64One) = (2 : Int) ^ 1074) ∧
    (-112 ≤ ex →
      let va := two52 <<< (-52 - ex).toNat
      sx < va ∧
      f64Sub f64One (.finite false sx ex) = roundRatio false (va - sx) 1 ex ∧
      f64Scaled1074 (f64Clamp (f64Sub f64One (.finite false sx ex)) f64Zero f64One) =
        f64Scaled1074 (roundRatio false (va - sx) 1 ex) ∧
      (va - sx) * 2 ^ (ex + 1074).toNat = two52 * 2 ^ (-52 + 1074 : Int).toNat - sx * 2 ^ (ex + 1074).toNat) := by
  have h252_pos : 0 < two52 := by decide
  have h252_lt : two52 < two53 := by decide
  have hcan' : -1074 ≤ ex ∧ 0 < sx ∧ sx < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    rcases hx with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> omega
  have hsc_lt : sx * 2 ^ (ex + 1074).toNat < two52 * 2 ^ (-52 + 1074 : Int).toNat := by
    have h1 : f64Scaled1074 f64One = ((two52 * 2 ^ (-52 + 1074 : Int).toNat : Nat) : Int) := by
      simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    have h2 : f64Scaled1074 (.finite false sx ex) = ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) := by
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    rw [← f64One_scaled1074, h1] at hlt1
    rw [h2] at hlt1
    exact Int.ofNat_lt.mp hlt1
  have hex_le53 : ex ≤ -53 := by
    by_cases h : ex ≤ -53
    · exact h
    · exfalso
      have ⟨hsx_lo, _, _⟩ := f64Canonical_normal_sig hx (by omega)
      have hm := Nat.mul_le_mul hsx_lo (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : (-52 + 1074 : Int).toNat ≤ (ex + 1074).toNat))
      omega
  refine ⟨hex_le53, ?_, ?_⟩
  · intro hlt112
    have hlt_f : ¬((-52 : Int) < ex) := by omega
    have hsh60 : (-52 : Int) - ex > 60 := by omega
    have hgt_vb : two52 <<< 56 > 1 := by
      rw [Nat.shiftLeft_eq]
      have h256 : 1 < 2 ^ 56 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 0 < 56)
      exact Nat.lt_of_lt_of_le h256 (Nat.le_mul_of_pos_left _ h252_pos)
    have hne_vb : (two52 <<< 56 == 1) = false := by
      cases h : (two52 <<< 56 == 1) <;> first | rfl | (rw [beq_iff_eq] at h; omega)
    have hsub_eq : f64Sub f64One (.finite false sx ex) = roundRatio false ((two52 <<< 56) - 1) 1 (-108) := by
      show f64Sub (.finite false two52 (-52)) (.finite false sx ex) = _
      rw [f64Sub_pp_unfold]
      simp only [hlt_f, ↓reduceIte, hsh60, hne_vb, Bool.false_eq_true, hgt_vb]
      rfl
    have hc_sub := f64Sub_canonical f64One (.finite false sx ex) f64One_canonical hx
    have hf_sub : f64IsFinite (f64Sub f64One (.finite false sx ex)) = true :=
      f64ExpLe_isFinite (f64Sub_expLe f64One (.finite false sx ex) 0 100 f64One_expLe0
        (by simp [f64ExpLe]; exact ⟨hcan'.2.1, hcan'.2.2, by omega⟩) (by omega) (by omega))
    rw [f64Clamp_zero_one_scaled1074 _ hc_sub hf_sub, hsub_eq, f64Sub_one_tiny_scaled1074]
    have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
    generalize (2 : Int) ^ 1074 = P at hp1074 ⊢
    omega
  · intro hge112
    intro va
    have hlt_f : ¬((-52 : Int) < ex) := by omega
    have hsh_f : ¬((-52 : Int) - ex > 60) := by omega
    have hsh_ge1 : 1 ≤ (-52 - ex).toNat := by omega
    have hva_ge : two53 ≤ va := by
      dsimp only [va]
      rw [Nat.shiftLeft_eq]
      have h1 : 2 ≤ 2 ^ (-52 - ex).toNat := by
        have : 2 ^ 1 ≤ 2 ^ (-52 - ex).toNat := Nat.pow_le_pow_right (by decide : 0 < 2) hsh_ge1
        simpa using this
      have hm := Nat.mul_le_mul_left two52 h1
      have h253 : two52 * 2 = two53 := by decide
      rwa [h253] at hm
    have hsx_lt_va : va > sx := by omega
    have hne_vb : (va == sx) = false := by
      cases h : (va == sx) <;> first | rfl | (rw [beq_iff_eq] at h; omega)
    have hsub_eq : f64Sub f64One (.finite false sx ex) = roundRatio false (va - sx) 1 ex := by
      show f64Sub (.finite false two52 (-52)) (.finite false sx ex) = _
      rw [f64Sub_pp_unfold]
      have hva_def : two52 <<< (-52 - ex).toNat = va := rfl
      simp only [hlt_f, ↓reduceIte, hsh_f, hva_def, hne_vb, Bool.false_eq_true, hsx_lt_va]
    have hpow_va : va * 2 ^ (ex + 1074).toNat = two52 * 2 ^ (-52 + 1074 : Int).toNat := by
      dsimp only [va]
      rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2
      omega
    have hdiff_nat : (va - sx) * 2 ^ (ex + 1074).toNat =
        two52 * 2 ^ (-52 + 1074 : Int).toNat - sx * 2 ^ (ex + 1074).toNat := by
      rw [Nat.sub_mul, hpow_va]
    have hlog : natLog2 (va - sx) ≤ 113 := by
      by_cases hl : 114 ≤ natLog2 (va - sx)
      · exfalso
        have h1 := pow_natLog2_le (va - sx) (by omega)
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        have hbd : va - sx < 2 ^ 114 := by
          dsimp only [va]
          rw [Nat.shiftLeft_eq]
          have hpow60 : 2 ^ (-52 - ex).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          have hm1 : two52 * 2 ^ (-52 - ex).toNat ≤ two52 * 2 ^ 60 := Nat.mul_le_mul_left two52 hpow60
          have h112 : two52 * 2 ^ 60 = 2 ^ 112 := by rw [two52_pow_eq, ← Nat.pow_add]
          have h114 : 2 ^ 112 < 2 ^ 114 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
          exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hm1 (by rw [h112]; exact h114))
        exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans h2 h1))
      · omega
    have hlog1 : natLog2 1 = 0 := by decide
    have herr := roundRatio_scaled1074_error (va - sx) 1 ex (by decide) (by omega)
    have hc_sub : f64Canonical (roundRatio false (va - sx) 1 ex) = true := herr.2.2.1
    have hf_sub : f64IsFinite (roundRatio false (va - sx) 1 ex) = true := herr.1
    have hnn_sub : 0 ≤ f64Scaled1074 (roundRatio false (va - sx) 1 ex) := f64Scaled1074_nonneg _ herr.2.1
    have hle1_sub : f64Scaled1074 (roundRatio false (va - sx) 1 ex) ≤ (2 : Int) ^ 1074 := by
      by_cases hok : f64Scaled1074 (roundRatio false (va - sx) 1 ex) ≤ (2 : Int) ^ 1074
      · exact hok
      · exfalso
        have hnr := roundRatio_nearest (va - sx) 1 ex (by omega) (by decide) (by omega)
          f64One f64One_canonical rfl rfl (by rw [f64One_scaled1074]; intro h; apply hok; rw [h]; exact Int.le_refl _)
        have hnear := hnr.1
        have hsc_den : scale2Den 1 (ex + 1074) = 1 := by
          unfold scale2Den; simp only [show ex + 1074 ≥ 0 by omega, ↓reduceIte]
        have hsc_num : scale2Num (va - sx) (ex + 1074) = (va - sx) * 2 ^ (ex + 1074).toNat := by
          unfold scale2Num; simp only [show ex + 1074 ≥ 0 by omega, ↓reduceIte]
        rw [hsc_den, hsc_num, Int.natCast_one, Int.mul_one, Int.mul_one, f64One_scaled1074] at hnear
        have h1 : (2 : Int) ^ 1074 = ((two52 * 2 ^ (-52 + 1074 : Int).toNat : Nat) : Int) := by
          rw [← f64One_scaled1074]; simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
        rw [hdiff_nat, h1, Int.ofNat_sub (Nat.le_of_lt hsc_lt)] at hnear
        rw [h1] at hok
        omega
    refine ⟨hsx_lt_va, hsub_eq, ?_, hdiff_nat⟩
    rw [← hsub_eq]
    rw [f64Clamp_zero_one_scaled1074 _ (hsub_eq ▸ hc_sub) (hsub_eq ▸ hf_sub), hsub_eq]
    generalize (2 : Int) ^ 1074 = P at hle1_sub ⊢
    omega

theorem f64Clamp_one_sub_antimono (x1 x2 : F64)
    (hx1 : f64Canonical x1 = true) (hx2 : f64Canonical x2 = true)
    (he1 : f64ExpLe 100 x1 = true) (he2 : f64ExpLe 100 x2 = true)
    (hle : f64Le x1 x2 = true) :
    f64Le (f64Clamp (f64Sub f64One x2) f64Zero f64One)
      (f64Clamp (f64Sub f64One x1) f64Zero f64One) = true := by
  have h1c := f64Clamp_canonical (f64Sub f64One x2) f64Zero f64One
    (f64Sub_canonical f64One x2 f64One_canonical hx2) f64Zero_canonical f64One_canonical
  have h2c := f64Clamp_canonical (f64Sub f64One x1) f64Zero f64One
    (f64Sub_canonical f64One x1 f64One_canonical hx1) f64Zero_canonical f64One_canonical
  have h1f := f64Clamp_zero_one_finite (f64Sub f64One x2)
  have h2f := f64Clamp_zero_one_finite (f64Sub f64One x1)
  rw [f64Le_iff_scaled1074 _ _ h1c h2c h1f h2f]
  have hx1f := f64ExpLe_isFinite he1
  have hx2f := f64ExpLe_isFinite he2
  have hsc_le := (f64Le_iff_scaled1074 x1 x2 hx1 hx2 hx1f hx2f).mp hle
  by_cases hnp1 : f64Scaled1074 x1 ≤ 0
  · rw [f64Clamp_one_sub_nonpos x1 hx1 he1 hnp1]
    have hc_s2 := f64Sub_canonical f64One x2 f64One_canonical hx2
    have hf_s2 : f64IsFinite (f64Sub f64One x2) = true :=
      f64ExpLe_isFinite (f64Sub_expLe f64One x2 0 100 f64One_expLe0 he2 (by omega) (by omega))
    rw [f64Clamp_zero_one_scaled1074 _ hc_s2 hf_s2]
    generalize (2 : Int) ^ 1074 = P
    omega
  · by_cases hge2 : (2 : Int) ^ 1074 ≤ f64Scaled1074 x2
    · rw [f64Clamp_one_sub_ge_one x2 hx2 he2 hge2]
      have hc_s1 := f64Sub_canonical f64One x1 f64One_canonical hx1
      have hf_s1 : f64IsFinite (f64Sub f64One x1) = true :=
        f64ExpLe_isFinite (f64Sub_expLe f64One x1 0 100 f64One_expLe0 he1 (by omega) (by omega))
      rw [f64Clamp_zero_one_scaled1074 _ hc_s1 hf_s1]
      have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
      generalize (2 : Int) ^ 1074 = P at hp1074 ⊢
      omega
    · have hlt1 : f64Scaled1074 x1 < (2 : Int) ^ 1074 := by omega
      have hlt2 : f64Scaled1074 x2 < (2 : Int) ^ 1074 := by omega
      have hpos1 : 0 < f64Scaled1074 x1 := by omega
      have hpos2 : 0 < f64Scaled1074 x2 := by omega
      have extract_pos : ∀ y : F64, f64Canonical y = true → 0 < f64Scaled1074 y →
          ∃ sy ey, y = .finite false sy ey := by
        intro y hy hpy
        cases y with
        | zero _ => simp [f64Scaled1074] at hpy
        | finite ny sy ey =>
          have hnf : ny = false := by
            cases ny
            · rfl
            · exfalso
              have hn := f64Scaled1074_neg_finite sy ey
              omega
          exact ⟨sy, ey, by subst hnf; rfl⟩
        | inf _ => simp [f64Scaled1074] at hpy
        | nan => simp [f64Scaled1074] at hpy
      obtain ⟨s1, e1, rfl⟩ := extract_pos x1 hx1 hpos1
      obtain ⟨s2, e2, rfl⟩ := extract_pos x2 hx2 hpos2
      have hm1 := f64Clamp_one_sub_mid_eq s1 e1 hx1 hlt1
      have hm2 := f64Clamp_one_sub_mid_eq s2 e2 hx2 hlt2
      by_cases he1_tiny : e1 < -112
      · rw [hm1.2.1 he1_tiny]
        have hc_s2 := f64Sub_canonical f64One (.finite false s2 e2) f64One_canonical hx2
        have hf_s2 : f64IsFinite (f64Sub f64One (.finite false s2 e2)) = true :=
          f64ExpLe_isFinite (f64Sub_expLe f64One (.finite false s2 e2) 0 100 f64One_expLe0 he2 (by omega) (by omega))
        rw [f64Clamp_zero_one_scaled1074 _ hc_s2 hf_s2]
        generalize (2 : Int) ^ 1074 = P
        omega
      · have he1_ge : -112 ≤ e1 := by omega
        have he2_ge : -112 ≤ e2 := by
          by_cases h : -112 ≤ e2
          · exact h
          · exfalso
            have hc1' := f64Canonical_normal_sig hx1 (by omega)
            have hex1' : 0 < s1 ∧ s1 < two53 := ⟨Nat.lt_of_lt_of_le (by decide : 0 < two52) hc1'.1, hc1'.2.1⟩
            have hc2' : -1074 ≤ e2 ∧ s2 < two53 := by
              simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx2
              rcases hx2 with ⟨⟨⟨_, h2⟩, h3⟩, _⟩ | ⟨⟨_, h2⟩, h3⟩ <;> omega
            have h1 : s2 * 2 ^ (e2 + 1074).toNat < two53 * 2 ^ (e2 + 1074).toNat :=
              Nat.mul_lt_mul_of_pos_right hc2'.2 (Nat.pow_pos (by decide : 0 < 2))
            have h2 : two53 * 2 ^ (e2 + 1074).toNat ≤ two52 * 2 ^ (e1 + 1074).toNat := by
              rw [two53_pow_eq, two52_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
              exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have h3 : two52 * 2 ^ (e1 + 1074).toNat ≤ s1 * 2 ^ (e1 + 1074).toNat :=
              Nat.mul_le_mul_right _ hc1'.1
            have hsc_nat : s1 * 2 ^ (e1 + 1074).toNat ≤ s2 * 2 ^ (e2 + 1074).toNat := by
              simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hsc_le
              exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using hsc_le)
            omega
        obtain ⟨hs1_lt, hsub1, hcl1, hdiff1⟩ := hm1.2.2 he1_ge
        obtain ⟨hs2_lt, hsub2, hcl2, hdiff2⟩ := hm2.2.2 he2_ge
        rw [hcl1, hcl2]
        have he1_can : -1074 ≤ e1 := by omega
        have he2_can : -1074 ≤ e2 := by omega
        have hlog_v : ∀ va s : Nat, ∀ e : Int, -112 ≤ e → e ≤ -53 → va = two52 <<< (-52 - e).toNat →
            s < va → natLog2 (va - s) ≤ 113 := by
          intro va s e he_lo he_hi hva_eq hsl
          by_cases hl : 114 ≤ natLog2 (va - s)
          · exfalso
            have h1 := pow_natLog2_le (va - s) (by omega)
            have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
            have hbd : va - s < 2 ^ 114 := by
              rw [hva_eq, Nat.shiftLeft_eq]
              have hpow60 : 2 ^ (-52 - e).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have hm1 : two52 * 2 ^ (-52 - e).toNat ≤ two52 * 2 ^ 60 := Nat.mul_le_mul_left two52 hpow60
              have h112 : two52 * 2 ^ 60 = 2 ^ 112 := by rw [two52_pow_eq, ← Nat.pow_add]
              have h114 : 2 ^ 112 < 2 ^ 114 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
              exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hm1 (by rw [h112]; exact h114))
            exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans h2 h1))
          · omega
        have hlog1 : natLog2 1 = 0 := by decide
        have hlog_a := hlog_v (two52 <<< (-52 - e1).toNat) s1 e1 he1_ge hm1.1 rfl hs1_lt
        have hlog_b := hlog_v (two52 <<< (-52 - e2).toNat) s2 e2 he2_ge hm2.1 rfl hs2_lt
        have hex1 : e1 + (natLog2 ((two52 <<< (-52 - e1).toNat) - s1) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
        have hex2 : e2 + (natLog2 ((two52 <<< (-52 - e2).toNat) - s2) : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
        have hsc_nat : s1 * 2 ^ (e1 + 1074).toNat ≤ s2 * 2 ^ (e2 + 1074).toNat := by
          simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hsc_le
          exact Int.ofNat_le.mp (by simpa [Int.natCast_mul, Int.natCast_pow] using hsc_le)
        have hcross : scale2Num ((two52 <<< (-52 - e2).toNat) - s2) (e2 + 1074) * scale2Den 1 (e1 + 1074) ≤
            scale2Num ((two52 <<< (-52 - e1).toNat) - s1) (e1 + 1074) * scale2Den 1 (e2 + 1074) := by
          unfold scale2Num scale2Den
          simp only [show e1 + 1074 ≥ 0 by omega, show e2 + 1074 ≥ 0 by omega, ↓reduceIte, Nat.mul_one]
          rw [hdiff1, hdiff2]
          omega
        have hm := roundRatio_mono ((two52 <<< (-52 - e2).toNat) - s2) 1 e2 ((two52 <<< (-52 - e1).toNat) - s1) 1 e1
          (by decide) (by decide) hex2 hex1 hcross
        have hca : f64Canonical (roundRatio false ((two52 <<< (-52 - e2).toNat) - s2) 1 e2) = true :=
          roundRatio_canonical false _ 1 e2
        have hcb : f64Canonical (roundRatio false ((two52 <<< (-52 - e1).toNat) - s1) 1 e1) = true :=
          roundRatio_canonical false _ 1 e1
        have hfa : f64IsFinite (roundRatio false ((two52 <<< (-52 - e2).toNat) - s2) 1 e2) = true :=
          (roundRatio_scaled1074_error _ 1 e2 (by decide) hex2).1
        have hfb : f64IsFinite (roundRatio false ((two52 <<< (-52 - e1).toNat) - s1) 1 e1) = true :=
          (roundRatio_scaled1074_error _ 1 e1 (by decide) hex1).1
        exact (f64Le_iff_scaled1074 _ _ hca hcb hfa hfb).mp hm

theorem f64Clamp_one_sub_scaled1074_error (x : F64)
    (hx : f64Canonical x = true) (hex : f64ExpLe 100 x = true) :
    2 * two53 * (f64Scaled1074 (f64Clamp (f64Sub f64One x) f64Zero f64One) +
      min (max (f64Scaled1074 x) 0) ((2 : Int) ^ 1074) - (2 : Int) ^ 1074).natAbs ≤
      2 * (2 ^ 1074) + two53 := by
  by_cases hnp : f64Scaled1074 x ≤ 0
  · rw [f64Clamp_one_sub_nonpos x hx hex hnp]
    have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
    have hz : ((2 : Int) ^ 1074 + min (max (f64Scaled1074 x) 0) ((2 : Int) ^ 1074) - (2 : Int) ^ 1074).natAbs = 0 := by
      generalize (2 : Int) ^ 1074 = P at hp1074 ⊢
      have hm : min (max (f64Scaled1074 x) 0) P = 0 := by omega
      rw [hm]; omega
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _
  · by_cases hge : (2 : Int) ^ 1074 ≤ f64Scaled1074 x
    · rw [f64Clamp_one_sub_ge_one x hx hex hge]
      have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
      have hz : (0 + min (max (f64Scaled1074 x) 0) ((2 : Int) ^ 1074) - (2 : Int) ^ 1074).natAbs = 0 := by
        generalize (2 : Int) ^ 1074 = P at hp1074 hge ⊢
        omega
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
    · have hlt1 : f64Scaled1074 x < (2 : Int) ^ 1074 := by omega
      have hpos : 0 < f64Scaled1074 x := by omega
      cases x with
      | zero _ => simp [f64Scaled1074] at hpos
      | inf _ => simp [f64ExpLe] at hex
      | nan => simp [f64ExpLe] at hex
      | finite nx sx ex =>
        have hnf : nx = false := by
          cases nx
          · rfl
          · exfalso
            have hn := f64Scaled1074_neg_finite sx ex
            omega
        subst hnf
        have hm := f64Clamp_one_sub_mid_eq sx ex hx hlt1
        have hp1074 : (0 : Int) ≤ (2 : Int) ^ 1074 := Int.pow_nonneg (by omega : (0 : Int) ≤ 2)
        have hcl_x : min (max (f64Scaled1074 (.finite false sx ex)) 0) ((2 : Int) ^ 1074) =
            f64Scaled1074 (.finite false sx ex) := by
          generalize (2 : Int) ^ 1074 = P at hp1074 hpos hlt1 ⊢
          omega
        rw [hcl_x]
        by_cases he_tiny : ex < -112
        · rw [hm.2.1 he_tiny]
          have hsub_abs : ((2 : Int) ^ 1074 + f64Scaled1074 (.finite false sx ex) - (2 : Int) ^ 1074).natAbs =
              sx * 2 ^ (ex + 1074).toNat := by
            have h1 : (2 : Int) ^ 1074 + f64Scaled1074 (.finite false sx ex) - (2 : Int) ^ 1074 =
                f64Scaled1074 (.finite false sx ex) := by
              generalize (2 : Int) ^ 1074 = P; omega
            rw [h1]
            simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
            have h2 : (sx : Int) * (2 : Int) ^ (ex + 1074).toNat = ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) := by
              rw [Int.natCast_mul, Int.natCast_pow]; rfl
            rw [h2, Int.natAbs_natCast]
          rw [hsub_abs]
          have hsx_lt : sx < two53 := by
            simp only [f64ExpLe, decide_eq_true_eq] at hex; omega
          have hm1 : two53 * (sx * 2 ^ (ex + 1074).toNat) ≤ 2 ^ 53 * (two53 * 2 ^ (ex + 1074).toNat) := by
            rw [two53_pow_eq]
            exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.mul_lt_mul_of_pos_right hsx_lt (Nat.pow_pos (by decide : 0 < 2))))
          have hm_all : ∀ K : Nat, 53 + 53 + (ex + 1074).toNat ≤ K →
              2 * two53 * (sx * 2 ^ (ex + 1074).toNat) ≤ 2 * (2 ^ K) + two53 := by
            intro K hK
            have hm2 : 2 ^ 53 * (two53 * 2 ^ (ex + 1074).toNat) ≤ 2 ^ K := by
              rw [two53_pow_eq, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
              exact Nat.pow_le_pow_right (by decide : 0 < 2) hK
            have hstep := Nat.mul_le_mul_left 2 (Nat.le_trans hm1 hm2)
            rw [← Nat.mul_assoc] at hstep
            exact Nat.le_trans hstep (Nat.le_add_right (2 * (2 ^ K)) two53)
          exact hm_all 1074 (by omega)
        · have he_ge : -112 ≤ ex := by omega
          obtain ⟨hs_lt, _, hcl, hdiff⟩ := hm.2.2 he_ge
          rw [hcl]
          have hlog : natLog2 ((two52 <<< (-52 - ex).toNat) - sx) ≤ 113 := by
            by_cases hl : 114 ≤ natLog2 ((two52 <<< (-52 - ex).toNat) - sx)
            · exfalso
              have h1 := pow_natLog2_le ((two52 <<< (-52 - ex).toNat) - sx) (by omega)
              have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
              have hbd : (two52 <<< (-52 - ex).toNat) - sx < 2 ^ 114 := by
                rw [Nat.shiftLeft_eq]
                have hpow60 : 2 ^ (-52 - ex).toNat ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
                have hm1 : two52 * 2 ^ (-52 - ex).toNat ≤ two52 * 2 ^ 60 := Nat.mul_le_mul_left two52 hpow60
                have h112 : two52 * 2 ^ 60 = 2 ^ 112 := by rw [two52_pow_eq, ← Nat.pow_add]
                have h114 : 2 ^ 112 < 2 ^ 114 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
                exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt hm1 (by rw [h112]; exact h114))
              exact absurd hbd (Nat.not_lt.mpr (Nat.le_trans h2 h1))
            · omega
          have hlog1 : natLog2 1 = 0 := by decide
          have herr := roundRatio_scaled1074_error ((two52 <<< (-52 - ex).toNat) - sx) 1 ex (by decide) (by omega)
          have hsc_den : scale2Den 1 (ex + 1074) = 1 := by
            unfold scale2Den; simp only [show ex + 1074 ≥ 0 by omega, ↓reduceIte]
          have hsc_num : scale2Num ((two52 <<< (-52 - ex).toNat) - sx) (ex + 1074) =
              ((two52 <<< (-52 - ex).toNat) - sx) * 2 ^ (ex + 1074).toNat := by
            unfold scale2Num; simp only [show ex + 1074 ≥ 0 by omega, ↓reduceIte]
          have herr2 := herr.2.2.2
          rw [hsc_den, hsc_num, Int.natCast_one, Int.mul_one, hdiff, Nat.mul_one] at herr2
          have hex_sub_le : sx * 2 ^ (ex + 1074).toNat < two52 * 2 ^ (-52 + 1074 : Int).toNat := by
            have h1 : f64Scaled1074 f64One = ((two52 * 2 ^ (-52 + 1074 : Int).toNat : Nat) : Int) := by
              simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
            have h2 : f64Scaled1074 (.finite false sx ex) = ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) := by
              simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
            rw [← f64One_scaled1074, h1] at hlt1
            rw [h2] at hlt1
            exact Int.ofNat_lt.mp hlt1
          have hone_eq : ((two52 * 2 ^ (-52 + 1074 : Int).toNat : Nat) : Int) = (2 : Int) ^ 1074 := by
            rw [← f64One_scaled1074]; simp only [f64One, f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
          have hsx_i : ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) = f64Scaled1074 (.finite false sx ex) := by
            simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
          have hsub_rew : ((two52 * 2 ^ (-52 + 1074 : Int).toNat - sx * 2 ^ (ex + 1074).toNat : Nat) : Int) =
              (2 : Int) ^ 1074 - f64Scaled1074 (.finite false sx ex) := by
            rw [Int.ofNat_sub (Nat.le_of_lt hex_sub_le), hone_eq, hsx_i]
          rw [hsub_rew] at herr2
          have habs_rew : (f64Scaled1074 (roundRatio false ((two52 <<< (-52 - ex).toNat) - sx) 1 ex) +
              f64Scaled1074 (.finite false sx ex) - (2 : Int) ^ 1074).natAbs =
              (f64Scaled1074 (roundRatio false ((two52 <<< (-52 - ex).toNat) - sx) 1 ex) -
                ((2 : Int) ^ 1074 - f64Scaled1074 (.finite false sx ex))).natAbs := by
            congr 1; omega
          rw [habs_rew]
          have hbound : two52 * 2 ^ (-52 + 1074 : Int).toNat - sx * 2 ^ (ex + 1074).toNat ≤ 2 ^ 1074 := by
            have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by
              rw [Int.natCast_pow]; rfl
            have hpow_nat : two52 * 2 ^ (-52 + 1074 : Int).toNat = 2 ^ 1074 := by
              apply Int.natCast_inj.mp
              rw [hpowK 1074]
              exact hone_eq
            exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_eq hpow_nat)
          omega

-- ============================================================================
-- 3. Sliding-Window PermitBucket: Model, Spec, Theorems
-- ============================================================================

structure PermitBucket where
  startedAt : Int
  previousCount : Nat
  currentCount : Nat
  deriving DecidableEq, Repr

structure PermitDecision where
  admitted : Bool
  retryAfterSeconds : Int
  deriving DecidableEq, Repr

def advanceBucket (b : PermitBucket) (now : Int) : PermitBucket :=
  let elapsed := now - b.startedAt
  if elapsed ≥ rateLimitTwoWindowsNs then
    { startedAt := now, previousCount := 0, currentCount := 0 }
  else if elapsed ≥ rateLimitWindowNs then
    { startedAt := b.startedAt + rateLimitWindowNs, previousCount := b.currentCount, currentCount := 0 }
  else
    b

def advanceBucketSpec (b b' : PermitBucket) (now : Int) : Prop :=
  (now - b.startedAt ≥ rateLimitTwoWindowsNs ∧
    b'.startedAt = now ∧ b'.previousCount = 0 ∧ b'.currentCount = 0) ∨
  (now - b.startedAt ≥ rateLimitWindowNs ∧ now - b.startedAt < rateLimitTwoWindowsNs ∧
    b'.startedAt = b.startedAt + rateLimitWindowNs ∧ b'.previousCount = b.currentCount ∧ b'.currentCount = 0) ∨
  (now - b.startedAt < rateLimitWindowNs ∧ b' = b)

theorem advanceBucket_sound (b : PermitBucket) (now : Int) :
    advanceBucketSpec b (advanceBucket b now) now := by
  unfold advanceBucket advanceBucketSpec
  dsimp only
  split
  · left; exact ⟨‹_›, rfl, rfl, rfl⟩
  · split
    · right; left; refine ⟨‹_›, ?_, rfl, rfl, rfl⟩; omega
    · right; right; exact ⟨by omega, rfl⟩

theorem advanceBucket_complete (b b' : PermitBucket) (now : Int)
    (h : advanceBucketSpec b b' now) : b' = advanceBucket b now := by
  unfold advanceBucket
  dsimp only
  rcases h with ⟨h2, hs, hp, hc⟩ | ⟨h1, h2, hs, hp, hc⟩ | ⟨h1, heq⟩
  · simp [h2]
    cases b'; simp_all
  · have hnot2 : ¬ (now - b.startedAt ≥ rateLimitTwoWindowsNs) := by omega
    simp [hnot2, h1]
    cases b'; simp_all
  · have hnot2 : ¬ (now - b.startedAt ≥ rateLimitTwoWindowsNs) := by
      simp only [rateLimitWindowNs, rateLimitTwoWindowsNs] at *; omega
    have hnot1 : ¬ (now - b.startedAt ≥ rateLimitWindowNs) := by omega
    simp [hnot2, hnot1, heq]

theorem advanceBucket_elapsed_lt_window (b : PermitBucket) (now : Int)
    (hle : b.startedAt ≤ now) :
    0 ≤ now - (advanceBucket b now).startedAt ∧
    now - (advanceBucket b now).startedAt < rateLimitWindowNs := by
  unfold advanceBucket rateLimitWindowNs rateLimitTwoWindowsNs
  dsimp only
  split
  · dsimp only; omega
  · split <;> (try dsimp only) <;> omega

theorem advanceBucket_of_lt (b : PermitBucket) (now : Int)
    (h1 : now - b.startedAt < rateLimitWindowNs) :
    advanceBucket b now = b := by
  have h2 : ¬(now - b.startedAt ≥ rateLimitTwoWindowsNs) := by
    simp only [rateLimitWindowNs, rateLimitTwoWindowsNs] at *; omega
  have h1' : ¬(now - b.startedAt ≥ rateLimitWindowNs) := by omega
  unfold advanceBucket
  dsimp only
  simp only [h2, h1', ↓reduceIte]

theorem advanceBucket_idempotent (b : PermitBucket) (now : Int)
    (hle : b.startedAt ≤ now) :
    advanceBucket (advanceBucket b now) now = advanceBucket b now := by
  have ⟨_, h1⟩ := advanceBucket_elapsed_lt_window b now hle
  exact advanceBucket_of_lt (advanceBucket b now) now h1

theorem advanceBucket_total_count_le (b : PermitBucket) (now : Int) :
    (advanceBucket b now).previousCount + (advanceBucket b now).currentCount ≤
    b.previousCount + b.currentCount := by
  unfold advanceBucket
  dsimp only
  split
  · simp
  · split <;> simp

-- Bucket Load & Retry-After (mirroring C3 double arithmetic)
def f64OneBillion : F64 := f64OfInt 1000000000
def f64WindowSeconds : F64 := f64OfInt 60

def getBucketLoad (b : PermitBucket) (now : Int) : F64 :=
  let elapsed := now - b.startedAt
  let elapsedSec := f64Div (f64OfInt elapsed) f64OneBillion
  let ratio := f64Div elapsedSec f64WindowSeconds
  let decay := f64Clamp (f64Sub f64One ratio) f64Zero f64One
  f64Add (f64Mul (f64OfNat b.previousCount) decay) (f64OfNat b.currentCount)

def countWaitSecondsF64 (b : PermitBucket) (now : Int) (permitsPerMinute : Int) : F64 :=
  let elapsedSeconds := f64Div (f64OfInt (now - b.startedAt)) f64OneBillion
  let waitRaw :=
    if b.currentCount ≥ permitsPerMinute.toNat ∧ permitsPerMinute ≥ 0 then
      f64Sub f64WindowSeconds elapsedSeconds
    else if b.previousCount == 0 then
      f64Sub f64WindowSeconds elapsedSeconds
    else
      let roomValue := f64Div (f64OfInt (permitsPerMinute - (b.currentCount : Int))) (f64OfNat b.previousCount)
      f64Sub (f64Mul f64WindowSeconds (f64Sub f64One roomValue)) elapsedSeconds
  f64Max waitRaw f64Zero

def countRetryAfterSeconds (b : PermitBucket) (now : Int) (permitsPerMinute : Int) : Int :=
  let waitSeconds := countWaitSecondsF64 b now permitsPerMinute
  let retryAfter := f64ToIntTrunc waitSeconds + 1
  min retryAfter rateLimitCeilingRetryAfter

def admitBucket (b : PermitBucket) (now : Int) (permitsPerMinute : Int) : PermitBucket × PermitDecision :=
  let b1 := advanceBucket b now
  let load := getBucketLoad b1 now
  if f64Le (f64OfInt permitsPerMinute) load then
    (b1, { admitted := false, retryAfterSeconds := countRetryAfterSeconds b1 now permitsPerMinute })
  else
    ({ b1 with currentCount := b1.currentCount + 1 }, { admitted := true, retryAfterSeconds := 0 })

-- Exact rational declarative spec for sliding-window load & retry-after
def exactBucketLoadNum (b : PermitBucket) (now : Int) : Int :=
  let elapsed := now - b.startedAt
  if elapsed ≤ 0 then
    ((b.previousCount : Int) + (b.currentCount : Int)) * rateLimitWindowNs
  else if elapsed ≥ rateLimitWindowNs then
    (b.currentCount : Int) * rateLimitWindowNs
  else
    (b.previousCount : Int) * (rateLimitWindowNs - elapsed) + (b.currentCount : Int) * rateLimitWindowNs

def exactBucketAdmits (b : PermitBucket) (now : Int) (permitsPerMinute : Int) : Bool :=
  exactBucketLoadNum b now < permitsPerMinute * rateLimitWindowNs

theorem f64OneBillion_eval : f64OneBillion = .finite false 8388608000000000 (-23) := by decide
theorem f64WindowSeconds_eval : f64WindowSeconds = .finite false 8444249301319680 (-47) := by decide
theorem f64One_expLe : f64ExpLe 0 f64One = true := by decide
theorem f64WindowSeconds_expLe : f64ExpLe (-47) f64WindowSeconds = true := by decide

theorem getBucketLoad_expLe (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    f64ExpLe 56 (getBucketLoad b now) = true := by
  unfold getBucketLoad
  dsimp only
  have h1 : f64ExpLe 12 (f64OfInt (now - b.startedAt)) = true := f64OfInt_expLe _ hel
  have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
    ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
  have h2 : f64ExpLe 36 (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) = true :=
    f64Div_expLe _ _ 12 (-23) h1 hb1 (by omega) (by omega)
  have hb2 : ∃ nb sb eb, f64WindowSeconds = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-47 : Int) ≤ eb :=
    ⟨false, 8444249301319680, -47, f64WindowSeconds_eval, by decide, by decide, by omega⟩
  have h3 : f64ExpLe 84 (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds) = true :=
    f64Div_expLe _ _ 36 (-47) h2 hb2 (by omega) (by omega)
  have h4 : f64ExpLe 86 (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) = true :=
    f64ExpLe_mono (by omega) (f64Sub_expLe f64One _ 0 84 f64One_expLe h3 (by omega) (by omega))
  have h5 : f64ExpLe 0 (f64Clamp _ f64Zero f64One) = true :=
    f64Clamp_zero_one_expLe _ (f64ExpLe_mono (by omega) h4)
  have hp_exp := f64OfNat_expLe b.previousCount hp
  have hc_exp := f64OfNat_expLe b.currentCount hc
  have hmul : f64ExpLe 54 (f64Mul (f64OfNat b.previousCount) _) = true :=
    f64Mul_expLe _ _ 0 0 hp_exp h5 (by omega) (by omega)
  exact f64ExpLe_mono (by omega) (f64Add_expLe _ (f64OfNat b.currentCount) 54 0 hmul hc_exp (by omega) (by omega))

theorem getBucketLoad_finite (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    f64IsFinite (getBucketLoad b now) = true :=
  f64ExpLe_isFinite (getBucketLoad_expLe b now hp hc hel)

theorem getBucketLoad_nonneg (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    f64IsNonNeg (getBucketLoad b now) = true := by
  unfold getBucketLoad
  dsimp only
  have hdec_nn : f64IsNonNeg (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One) = true :=
    f64Clamp_zero_one_nonneg _
  have hdec_exp : f64ExpLe 0 (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One) = true := by
    have h1 := f64OfInt_expLe _ hel
    have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
      ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
    have h2 := f64Div_expLe _ _ 12 (-23) h1 hb1 (by omega) (by omega)
    have hb2 : ∃ nb sb eb, f64WindowSeconds = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-47 : Int) ≤ eb :=
      ⟨false, 8444249301319680, -47, f64WindowSeconds_eval, by decide, by decide, by omega⟩
    have h3 := f64Div_expLe _ _ 36 (-47) h2 hb2 (by omega) (by omega)
    have h4 := f64Sub_expLe f64One _ 0 84 f64One_expLe h3 (by omega) (by omega)
    exact f64Clamp_zero_one_expLe _ (f64ExpLe_mono (by omega) h4)
  have hdec_fin : f64IsFinite (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One) = true :=
    f64ExpLe_isFinite hdec_exp
  have hp_nn : f64IsNonNeg (f64OfNat b.previousCount) = true := f64OfNat_nonneg _
  have hc_nn : f64IsNonNeg (f64OfNat b.currentCount) = true := f64OfNat_nonneg _
  have hp_fin : f64IsFinite (f64OfNat b.previousCount) = true := f64ExpLe_isFinite (f64OfNat_expLe _ hp)
  have hc_fin : f64IsFinite (f64OfNat b.currentCount) = true := f64ExpLe_isFinite (f64OfNat_expLe _ hc)
  have hmul_nn := f64Mul_nonneg_finite _ _ hp_nn hdec_nn hp_fin hdec_fin
  have hmul_fin := f64ExpLe_isFinite (f64Mul_expLe _ _ 0 0 (f64OfNat_expLe _ hp) hdec_exp (by omega) (by omega))
  exact f64Add_nonneg_finite _ _ hmul_nn hc_nn hmul_fin hc_fin

theorem getBucketLoad_zero_counts (startedAt now : Int) :
    getBucketLoad { startedAt := startedAt, previousCount := 0, currentCount := 0 } now = f64Zero := by
  unfold getBucketLoad
  dsimp only
  have h0 : f64OfNat 0 = f64Zero := by decide
  rw [h0]
  have hfin := f64Clamp_zero_one_finite (f64Sub f64One (f64Div (f64Div (f64OfInt (now - startedAt)) f64OneBillion) f64WindowSeconds))
  cases hdec : f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One with
  | zero neg => cases neg <;> decide
  | finite neg sig exp => simp [f64Mul, f64Add, f64Zero]
  | inf _ => rw [hdec] at hfin; simp [f64IsFinite] at hfin
  | nan => rw [hdec] at hfin; simp [f64IsFinite] at hfin

theorem getBucketLoad_after_window (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hel : now - b.startedAt = rateLimitWindowNs) :
    getBucketLoad b now = f64OfNat b.currentCount := by
  unfold getBucketLoad
  dsimp only
  rw [hel]
  have hdec : f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt rateLimitWindowNs) f64OneBillion) f64WindowSeconds)) f64Zero f64One = f64Zero := by
    decide
  rw [hdec]
  have hp_fin : f64IsFinite (f64OfNat b.previousCount) = true := f64ExpLe_isFinite (f64OfNat_expLe _ hp)
  have hmul : f64Mul (f64OfNat b.previousCount) f64Zero = f64Zero := by
    by_cases hpz : b.previousCount = 0
    · rw [hpz]; decide
    · obtain ⟨sig, exp, heqp, _, _, _, _⟩ := f64OfNat_normal b.previousCount (by omega) hp
      rw [heqp]; simp [f64Mul, f64Zero]
  rw [hmul]
  by_cases hcz : b.currentCount = 0
  · rw [hcz]; decide
  · obtain ⟨sig, exp, heq, _⟩ := f64OfNat_normal b.currentCount (by omega) hc
    rw [heq]; rfl

-- Theorems for countRetryAfterSeconds
theorem countWaitSecondsF64_nonneg_finite (b : PermitBucket) (now permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    f64IsNonNeg (countWaitSecondsF64 b now permits) = true ∧
    f64IsFinite (countWaitSecondsF64 b now permits) = true := by
  unfold countWaitSecondsF64
  dsimp only
  have h1 := f64OfInt_expLe _ hel
  have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
    ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
  have h2 := f64Div_expLe _ _ 12 (-23) h1 hb1 (by omega) (by omega)
  have hwaitExp : f64ExpLe 100 (if b.currentCount ≥ permits.toNat ∧ permits ≥ 0 then
      f64Sub f64WindowSeconds (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)
    else if b.previousCount == 0 then
      f64Sub f64WindowSeconds (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)
    else
      f64Sub (f64Mul f64WindowSeconds (f64Sub f64One (f64Div (f64OfInt (permits - (b.currentCount : Int))) (f64OfNat b.previousCount))))
        (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)) = true := by
    split
    · exact f64ExpLe_mono (by omega) (f64Sub_expLe _ _ (-47) 36 f64WindowSeconds_expLe h2 (by omega) (by omega))
    · split
      · exact f64ExpLe_mono (by omega) (f64Sub_expLe _ _ (-47) 36 f64WindowSeconds_expLe h2 (by omega) (by omega))
      · next hnot =>
        have hprev_pos : 0 < b.previousCount := by
          have : b.previousCount ≠ 0 := by intro hz; apply hnot; simp [hz]
          omega
        have hroom_num : (permits - (b.currentCount : Int)).natAbs < 2 ^ 63 := by omega
        have hnum := f64OfInt_expLe (permits - (b.currentCount : Int)) hroom_num
        obtain ⟨sig, exp, hprev_eq, hs1, hs2, he1, _⟩ := f64OfNat_normal b.previousCount hprev_pos hp
        have hb_prev : ∃ nb sb eb, f64OfNat b.previousCount = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-53 : Int) ≤ eb :=
          ⟨false, sig, exp, hprev_eq, hs1, hs2, he1⟩
        have hdiv := f64Div_expLe _ _ 12 (-53) hnum hb_prev (by omega) (by omega)
        have hsub1 := f64Sub_expLe f64One _ 0 66 f64One_expLe hdiv (by omega) (by omega)
        have hmul := f64Mul_expLe f64WindowSeconds _ (-47) 68 f64WindowSeconds_expLe hsub1 (by omega) (by omega)
        exact f64ExpLe_mono (by omega) (f64Sub_expLe _ _ 75 36 hmul h2 (by omega) (by omega))
  have hfin := f64ExpLe_isFinite hwaitExp
  have hne : (if b.currentCount ≥ permits.toNat ∧ permits ≥ 0 then
      f64Sub f64WindowSeconds (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)
    else if b.previousCount == 0 then
      f64Sub f64WindowSeconds (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)
    else
      f64Sub (f64Mul f64WindowSeconds (f64Sub f64One (f64Div (f64OfInt (permits - (b.currentCount : Int))) (f64OfNat b.previousCount))))
        (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion)) ≠ F64.nan := by
    intro h; rw [h] at hfin; simp [f64IsFinite] at hfin
  exact ⟨f64Max_zero_right_nonneg _ hne, f64ExpLe_isFinite (f64Max_zero_right_expLe _ 100 hwaitExp)⟩

theorem countRetryAfterSeconds_in_bounds (b : PermitBucket) (now permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    1 ≤ countRetryAfterSeconds b now permits ∧
    countRetryAfterSeconds b now permits ≤ rateLimitCeilingRetryAfter := by
  unfold countRetryAfterSeconds
  have hnn := (countWaitSecondsF64_nonneg_finite b now permits hp hc hperm hel).1
  have hge0 : 0 ≤ f64ToIntTrunc (countWaitSecondsF64 b now permits) := f64ToIntTrunc_nonneg _ hnn
  simp only [rateLimitCeilingRetryAfter]
  omega

theorem countRetryAfterSeconds_overflow_free (b : PermitBucket) (now permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    int64Min ≤ countRetryAfterSeconds b now permits ∧
    countRetryAfterSeconds b now permits ≤ int64Max := by
  have ⟨h1, h2⟩ := countRetryAfterSeconds_in_bounds b now permits hp hc hperm hel
  simp only [int64Min, int64Max, rateLimitCeilingRetryAfter] at *
  omega

theorem countRetryAfterSeconds_at_zero_elapsed_curr_ge (b : PermitBucket) (permits : Int)
    (hge : b.currentCount ≥ permits.toNat) (hp : 0 ≤ permits) :
    countRetryAfterSeconds b b.startedAt permits = 61 := by
  unfold countRetryAfterSeconds countWaitSecondsF64
  dsimp only
  simp only [Int.sub_self, hge, hp, and_self, ↓reduceIte]
  decide

theorem countRetryAfterSeconds_after_window_empty_prev (b : PermitBucket) (now permits : Int)
    (hprev : b.previousCount = 0) (hel : now - b.startedAt = rateLimitWindowNs) :
    countRetryAfterSeconds b now permits = 1 := by
  unfold countRetryAfterSeconds countWaitSecondsF64
  dsimp only
  rw [hel, hprev]
  by_cases hc : b.currentCount ≥ permits.toNat ∧ permits ≥ 0
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]; decide
  · simp only [hc, ↓reduceIte, beq_self_eq_true]; decide

theorem countRetryAfterSeconds_prev_zero_ignores_permits (b : PermitBucket) (now p1 p2 : Int)
    (hprev : b.previousCount = 0)
    (hc1 : b.currentCount < p1.toNat) (hc2 : b.currentCount < p2.toNat) :
    countRetryAfterSeconds b now p1 = countRetryAfterSeconds b now p2 := by
  unfold countRetryAfterSeconds countWaitSecondsF64
  dsimp only
  have hn1 : ¬(b.currentCount ≥ p1.toNat ∧ p1 ≥ 0) := by omega
  have hn2 : ¬(b.currentCount ≥ p2.toNat ∧ p2 ≥ 0) := by omega
  simp only [hn1, hn2, ↓reduceIte, hprev, beq_self_eq_true]

-- Theorems for admitBucket
theorem admitBucket_decision_retry_invariant (b : PermitBucket) (now permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hle : b.startedAt ≤ now) :
    ((admitBucket b now permits).2.admitted = true →
      (admitBucket b now permits).2.retryAfterSeconds = 0) ∧
    ((admitBucket b now permits).2.admitted = false →
      1 ≤ (admitBucket b now permits).2.retryAfterSeconds ∧
      (admitBucket b now permits).2.retryAfterSeconds ≤ 61) := by
  have hbounds : 1 ≤ countRetryAfterSeconds (advanceBucket b now) now permits ∧
      countRetryAfterSeconds (advanceBucket b now) now permits ≤ 61 := by
    have hadv_p : (advanceBucket b now).previousCount < 2 ^ 32 := by
      unfold advanceBucket; dsimp only
      by_cases h2 : now - b.startedAt ≥ rateLimitTwoWindowsNs
      · simp [h2]
      · by_cases h1 : now - b.startedAt ≥ rateLimitWindowNs
        · simp [h2, h1, hc]
        · simp [h2, h1, hp]
    have hadv_c : (advanceBucket b now).currentCount < 2 ^ 32 := by
      unfold advanceBucket; dsimp only
      by_cases h2 : now - b.startedAt ≥ rateLimitTwoWindowsNs
      · simp [h2]
      · by_cases h1 : now - b.startedAt ≥ rateLimitWindowNs
        · simp [h2, h1]
        · simp [h2, h1, hc]
    have hadv_el : (now - (advanceBucket b now).startedAt).natAbs < 2 ^ 63 := by
      have ⟨h0, h1⟩ := advanceBucket_elapsed_lt_window b now hle
      simp only [rateLimitWindowNs] at h1
      omega
    exact countRetryAfterSeconds_in_bounds _ now permits hadv_p hadv_c hperm hadv_el
  unfold admitBucket
  dsimp only
  split
  · constructor
    · intro h; simp at h
    · intro _; exact hbounds
  · constructor
    · intro _; rfl
    · intro h; simp at h

theorem admitBucket_fresh_admits (now permits : Int) (hlo : 1 ≤ permits) (hhi : permits < 2 ^ 32) :
    let b0 : PermitBucket := { startedAt := now, previousCount := 0, currentCount := 0 }
    (admitBucket b0 now permits).2 = { admitted := true, retryAfterSeconds := 0 } ∧
    (admitBucket b0 now permits).1 = { startedAt := now, previousCount := 0, currentCount := 1 } := by
  unfold admitBucket
  dsimp only
  have hadv : advanceBucket { startedAt := now, previousCount := 0, currentCount := 0 } now =
      { startedAt := now, previousCount := 0, currentCount := 0 } := by
    unfold advanceBucket; simp [rateLimitTwoWindowsNs, rateLimitWindowNs]
  rw [hadv, getBucketLoad_zero_counts]
  obtain ⟨sig, exp, heq, _, _, _, _⟩ := f64OfNat_normal permits.toNat (by omega) (by omega)
  have hof : f64OfInt permits = f64OfNat permits.toNat := by
    unfold f64OfNat; rw [Int.toNat_of_nonneg (by omega)]
  rw [hof, heq]
  have hle_false : f64Le (.finite false sig exp) f64Zero = false := by
    simp [f64Le, f64Lt, f64Zero]
  simp [hle_false]

theorem admitBucket_reject_preserves_counts (b : PermitBucket) (now permits : Int)
    (hrej : (admitBucket b now permits).2.admitted = false) :
    (admitBucket b now permits).1 = advanceBucket b now := by
  unfold admitBucket at hrej ⊢
  dsimp only at hrej ⊢
  split at hrej
  · next h => simp [h]
  · simp at hrej

theorem admitBucket_two_windows_resets_and_admits (b : PermitBucket) (now permits : Int)
    (h2 : now - b.startedAt ≥ rateLimitTwoWindowsNs) (hlo : 1 ≤ permits) (hhi : permits < 2 ^ 32) :
    (admitBucket b now permits).2.admitted = true ∧
    (admitBucket b now permits).1 = { startedAt := now, previousCount := 0, currentCount := 1 } := by
  unfold admitBucket
  dsimp only
  have hadv : advanceBucket b now = { startedAt := now, previousCount := 0, currentCount := 0 } := by
    unfold advanceBucket; simp [h2]
  rw [hadv, getBucketLoad_zero_counts]
  obtain ⟨sig, exp, heq, _, _, _, _⟩ := f64OfNat_normal permits.toNat (by omega) (by omega)
  have hof : f64OfInt permits = f64OfNat permits.toNat := by
    unfold f64OfNat; rw [Int.toNat_of_nonneg (by omega)]
  rw [hof, heq]
  have hle_false : f64Le (.finite false sig exp) f64Zero = false := by
    simp [f64Le, f64Lt, f64Zero]
  simp [hle_false]

private theorem natLog2_lt64 (n : Nat) (hn : n < 2 ^ 63) : natLog2 n ≤ 63 := by
  by_cases hn0 : n = 0
  · subst hn0; decide
  · by_cases hl : 64 ≤ natLog2 n
    · exfalso
      have h1 := pow_natLog2_le n (by omega)
      have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
      have hbd : 2 ^ 63 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
      omega
    · omega

private theorem f64OfNat_of_lt53_props (n : Nat) (hn : n < two53) :
    f64Canonical (f64OfNat n) = true ∧
    f64IsFinite (f64OfNat n) = true ∧
    f64IsNonNeg (f64OfNat n) = true ∧
    f64ExpLe 52 (f64OfNat n) = true ∧
    f64Scaled1074 (f64OfNat n) = (n : Int) * (2 : Int) ^ 1074 := by
  have hlog : natLog2 n ≤ 52 := by
    by_cases hn0 : n = 0
    · subst hn0; decide
    · by_cases hl : 53 ≤ natLog2 n
      · exfalso
        have h1 := pow_natLog2_le n (by omega)
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hl
        rw [← two53_pow_eq] at h2; omega
      · omega
  have hexp : f64ExpLe 52 (f64OfNat n) = true := by
    have h253_63 : two53 < 2 ^ 63 := by rw [two53_pow_eq]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)
    exact f64ExpLe_mono (by omega : (12 : Int) ≤ 52) (f64OfInt_expLe (n : Int) (by omega))
  exact ⟨f64OfNat_canonical n, f64ExpLe_isFinite hexp, f64OfNat_nonneg n, hexp, f64OfNat_scaled1074 n hn⟩

private theorem f64Scaled1074_eq_of_pos {x y : F64}
    (hx : f64Canonical x = true) (hy : f64Canonical y = true)
    (hfx : f64IsFinite x = true) (hfy : f64IsFinite y = true)
    (hpos : 0 < f64Scaled1074 y) (heq : f64Scaled1074 x = f64Scaled1074 y) :
    x = y := by
  have hposx : 0 < f64Scaled1074 x := by omega
  have extract : ∀ z : F64, f64Canonical z = true → f64IsFinite z = true → 0 < f64Scaled1074 z →
      ∃ sz ez, z = .finite false sz ez := by
    intro z hz hfz hpz
    cases z with
    | zero _ => simp [f64Scaled1074] at hpz
    | finite nz sz ez =>
      have hnf : nz = false := by
        cases nz
        · rfl
        · exfalso; have hn := f64Scaled1074_neg_finite sz ez; omega
      exact ⟨sz, ez, by subst hnf; rfl⟩
    | inf _ => simp [f64IsFinite] at hfz
    | nan => simp [f64IsFinite] at hfz
  obtain ⟨sx, ex, rfl⟩ := extract x hx hfx hposx
  obtain ⟨sy, ey, rfl⟩ := extract y hy hfy hpos
  have h252_lt : two52 < two53 := by decide
  have hcanx : -1074 ≤ ex ∧ sx < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
    rcases hx with h | h <;> omega
  have hcany : -1074 ≤ ey ∧ sy < two53 := by
    simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hy
    rcases hy with h | h <;> omega
  have hsc : sx * 2 ^ (ex + 1074).toNat = sy * 2 ^ (ey + 1074).toNat := by
    have h1 : f64Scaled1074 (.finite false sx ex) = ((sx * 2 ^ (ex + 1074).toNat : Nat) : Int) := by
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    have h2 : f64Scaled1074 (.finite false sy ey) = ((sy * 2 ^ (ey + 1074).toNat : Nat) : Int) := by
      simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    rw [h1, h2] at heq
    exact Int.ofNat_inj.mp heq
  have hex_eq : ex = ey := by
    by_cases hne : ex = ey
    · exact hne
    · exfalso
      by_cases hlt : ex < ey
      · have hy_gt : -1074 < ey := by omega
        have ⟨hsy_lo, _, _⟩ := f64Canonical_normal_sig hy hy_gt
        have h1 : sx * 2 ^ (ex + 1074).toNat < two53 * 2 ^ (ex + 1074).toNat :=
          Nat.mul_lt_mul_of_pos_right hcanx.2 (Nat.pow_pos (by decide : 0 < 2))
        have h2 : two53 * 2 ^ (ex + 1074).toNat ≤ two52 * 2 ^ (ey + 1074).toNat := by
          rw [two53_pow_eq, two52_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h3 : two52 * 2 ^ (ey + 1074).toNat ≤ sy * 2 ^ (ey + 1074).toNat :=
          Nat.mul_le_mul_right _ hsy_lo
        omega
      · have hx_gt : -1074 < ex := by omega
        have ⟨hsx_lo, _, _⟩ := f64Canonical_normal_sig hx hx_gt
        have h1 : sy * 2 ^ (ey + 1074).toNat < two53 * 2 ^ (ey + 1074).toNat :=
          Nat.mul_lt_mul_of_pos_right hcany.2 (Nat.pow_pos (by decide : 0 < 2))
        have h2 : two53 * 2 ^ (ey + 1074).toNat ≤ two52 * 2 ^ (ex + 1074).toNat := by
          rw [two53_pow_eq, two52_pow_eq, ← Nat.pow_add, ← Nat.pow_add]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h3 : two52 * 2 ^ (ex + 1074).toNat ≤ sx * 2 ^ (ex + 1074).toNat :=
          Nat.mul_le_mul_right _ hsx_lo
        omega
  subst hex_eq
  have hsx_eq : sx = sy := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) hsc
  subst hsx_eq
  rfl

private theorem f64Clamp_zero_eq_of_scaled0 {x : F64}
    (hx : f64Canonical x = true) (_hfx : f64IsFinite x = true)
    (hsc : f64Scaled1074 (f64Clamp x f64Zero f64One) = 0) :
    ∃ neg, f64Clamp x f64Zero f64One = .zero neg := by
  have hc := f64Clamp_canonical x f64Zero f64One hx f64Zero_canonical f64One_canonical
  have hf := f64Clamp_zero_one_finite x
  cases hcl : f64Clamp x f64Zero f64One with
  | zero neg => exact ⟨neg, rfl⟩
  | finite neg sig exp =>
    exfalso
    rw [hcl] at hc
    have hpos : 0 < sig := by
      have : 0 < two52 := by decide
      simp only [f64Canonical, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with h | h <;> omega
    rw [hcl] at hsc
    cases neg
    · simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at hsc
      have : 0 < (sig : Int) * (2 : Int) ^ (exp + 1074).toNat :=
        Int.mul_pos (Int.natCast_pos.mpr hpos) (Int.pow_pos (by omega : (0 : Int) < 2))
      omega
    · have hnn := f64Clamp_zero_one_nonneg x
      rw [hcl] at hnn
      simp [f64IsNonNeg] at hnn
  | inf _ => rw [hcl] at hf; simp [f64IsFinite] at hf
  | nan => rw [hcl] at hf; simp [f64IsFinite] at hf

private theorem f64OfInt_nonneg_i64 (a : Int) (ha0 : 0 ≤ a) (ha : a.natAbs < 2 ^ 63) :
    f64IsNonNeg (f64OfInt a) = true := by
  by_cases haz : a = 0
  · subst haz; decide
  · have hpos : 0 < a := by omega
    have hlog := natLog2_lt64 a.natAbs ha
    have hlog1 : natLog2 1 = 0 := by decide
    have hex : (0 : Int) + (natLog2 a.natAbs : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
    have hpa : f64OfInt a = roundRatio false a.natAbs 1 0 := by
      unfold f64OfInt
      have h1 : ¬(a == 0) := by intro h; simp at h; omega
      have h2 : ¬(a < 0) := by omega
      simp [h1, h2]
    rw [hpa]
    exact (roundRatio_scaled1074_error a.natAbs 1 0 (by decide) hex).2.1

private theorem f64OfInt_mono_i64 (a b : Int)
    (ha : a.natAbs < 2 ^ 63) (hb : b.natAbs < 2 ^ 63) (hle : a ≤ b) :
    f64Le (f64OfInt a) (f64OfInt b) = true := by
  have hca := f64OfInt_canonical a
  have hcb := f64OfInt_canonical b
  have hfa := f64ExpLe_isFinite (f64OfInt_expLe a ha)
  have hfb := f64ExpLe_isFinite (f64OfInt_expLe b hb)
  have hlog1 : natLog2 1 = 0 := by decide
  rw [f64Le_iff_scaled1074 _ _ hca hcb hfa hfb]
  by_cases hb_neg : b < 0
  · have ha_neg : a < 0 := by omega
    have hna : f64OfInt a = f64Neg (roundRatio false a.natAbs 1 0) := by
      unfold f64OfInt
      have h1 : ¬(a == 0) := by intro h; simp at h; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, ha_neg]
      exact roundRatio_neg a.natAbs 1 0
    have hnb : f64OfInt b = f64Neg (roundRatio false b.natAbs 1 0) := by
      unfold f64OfInt
      have h1 : ¬(b == 0) := by intro h; simp at h; omega
      simp only [h1, Bool.false_eq_true, ↓reduceIte, hb_neg]
      exact roundRatio_neg b.natAbs 1 0
    have hla := natLog2_lt64 a.natAbs ha
    have hlb := natLog2_lt64 b.natAbs hb
    have hexb : (0 : Int) + (natLog2 b.natAbs : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
    have hexa : (0 : Int) + (natLog2 a.natAbs : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
    have hcross : scale2Num b.natAbs (0 + 1074) * scale2Den 1 (0 + 1074) ≤
        scale2Num a.natAbs (0 + 1074) * scale2Den 1 (0 + 1074) := by
      unfold scale2Num scale2Den
      simp only [show (0 : Int) + 1074 ≥ 0 by omega, ↓reduceIte, Nat.mul_one]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := roundRatio_mono b.natAbs 1 0 a.natAbs 1 0 (by decide) (by decide) hexb hexa hcross
    have hrb := roundRatio_scaled1074_error b.natAbs 1 0 (by decide) hexb
    have hra := roundRatio_scaled1074_error a.natAbs 1 0 (by decide) hexa
    have hsc := (f64Le_iff_scaled1074 _ _ hrb.2.2.1 hra.2.2.1 hrb.1 hra.1).mp hm
    rw [hna, hnb, f64Neg_scaled1074, f64Neg_scaled1074]
    omega
  · have hb_ge0 : 0 ≤ b := by omega
    have hnn_b := f64Scaled1074_nonneg _ (f64OfInt_nonneg_i64 b hb_ge0 hb)
    by_cases ha_le0 : a ≤ 0
    · have hnp_a : f64Scaled1074 (f64OfInt a) ≤ 0 := by
        by_cases haz : a = 0
        · subst haz; simp [f64OfInt, f64Zero, f64Scaled1074]
        · have ha_neg : a < 0 := by omega
          have hna : f64OfInt a = f64Neg (roundRatio false a.natAbs 1 0) := by
            unfold f64OfInt
            have h1 : ¬(a == 0) := by intro h; simp at h; omega
            simp only [h1, Bool.false_eq_true, ↓reduceIte, ha_neg]
            exact roundRatio_neg a.natAbs 1 0
          have hra := roundRatio_scaled1074_error a.natAbs 1 0 (by decide)
            (by have := natLog2_lt64 a.natAbs ha; omega)
          have hnn_a := f64Scaled1074_nonneg _ hra.2.1
          rw [hna, f64Neg_scaled1074]
          omega
      omega
    · have ha_pos : 0 < a := by omega
      have hb_pos : 0 < b := by omega
      have hpa : f64OfInt a = roundRatio false a.natAbs 1 0 := by
        unfold f64OfInt
        have h1 : ¬(a == 0) := by intro h; simp at h; omega
        have h2 : ¬(a < 0) := by omega
        simp [h1, h2]
      have hpb : f64OfInt b = roundRatio false b.natAbs 1 0 := by
        unfold f64OfInt
        have h1 : ¬(b == 0) := by intro h; simp at h; omega
        have h2 : ¬(b < 0) := by omega
        simp [h1, h2]
      have hla := natLog2_lt64 a.natAbs ha
      have hlb := natLog2_lt64 b.natAbs hb
      have hexa : (0 : Int) + (natLog2 a.natAbs : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
      have hexb : (0 : Int) + (natLog2 b.natAbs : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
      have hcross : scale2Num a.natAbs (0 + 1074) * scale2Den 1 (0 + 1074) ≤
          scale2Num b.natAbs (0 + 1074) * scale2Den 1 (0 + 1074) := by
        unfold scale2Num scale2Den
        simp only [show (0 : Int) + 1074 ≥ 0 by omega, ↓reduceIte, Nat.mul_one]
        exact Nat.mul_le_mul_right _ (by omega)
      have hm := roundRatio_mono a.natAbs 1 0 b.natAbs 1 0 (by decide) (by decide) hexa hexb hcross
      have hra := roundRatio_scaled1074_error a.natAbs 1 0 (by decide) hexa
      have hrb := roundRatio_scaled1074_error b.natAbs 1 0 (by decide) hexb
      rw [hpa, hpb]
      exact (f64Le_iff_scaled1074 _ _ hra.2.2.1 hrb.2.2.1 hra.1 hrb.1).mp hm

private theorem f64OneBillion_scaled1074 :
    f64Scaled1074 f64OneBillion = 1000000000 * (2 : Int) ^ 1074 := by
  rw [f64OneBillion_eval]
  simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
  have h1 : ((8388608000000000 : Nat) : Int) = 1000000000 * (2 : Int) ^ 23 := by decide
  have hpow : ∀ e : Int, ∀ K : Nat, 23 ≤ K → e = (K : Int) →
      (2 : Int) ^ 23 * (2 : Int) ^ (-23 + e).toNat = (2 : Int) ^ K := by
    intro e K hK he
    subst he
    rw [← Int.pow_add]
    congr 1; omega
  rw [h1, Int.mul_assoc, hpow 1074 1074 (by omega) rfl]

private theorem f64WindowSeconds_scaled1074 :
    f64Scaled1074 f64WindowSeconds = 60 * (2 : Int) ^ 1074 := by
  rw [f64WindowSeconds_eval]
  simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte]
  have h1 : ((8444249301319680 : Nat) : Int) = 60 * (2 : Int) ^ 47 := by decide
  have hpow : ∀ e : Int, ∀ K : Nat, 47 ≤ K → e = (K : Int) →
      (2 : Int) ^ 47 * (2 : Int) ^ (-47 + e).toNat = (2 : Int) ^ K := by
    intro e K hK he
    subst he
    rw [← Int.pow_add]
    congr 1; omega
  rw [h1, Int.mul_assoc, hpow 1074 1074 (by omega) rfl]

private theorem getBucketLoad_decay_props (elapsed : Int) (hel : elapsed.natAbs < 2 ^ 63) :
    let wf := f64Div (f64Div (f64OfInt elapsed) f64OneBillion) f64WindowSeconds
    let dv := f64Clamp (f64Sub f64One wf) f64Zero f64One
    f64Canonical wf = true ∧
    f64ExpLe 100 wf = true ∧
    f64Canonical dv = true ∧
    f64IsFinite dv = true ∧
    f64IsNonNeg dv = true ∧
    f64ExpLe 0 dv = true := by
  have h1 : f64ExpLe 12 (f64OfInt elapsed) = true := f64OfInt_expLe _ hel
  have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
    ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
  have h2 : f64ExpLe 36 (f64Div (f64OfInt elapsed) f64OneBillion) = true :=
    f64Div_expLe _ _ 12 (-23) h1 hb1 (by omega) (by omega)
  have hb2 : ∃ nb sb eb, f64WindowSeconds = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-47 : Int) ≤ eb :=
    ⟨false, 8444249301319680, -47, f64WindowSeconds_eval, by decide, by decide, by omega⟩
  have h3 : f64ExpLe 84 (f64Div (f64Div (f64OfInt elapsed) f64OneBillion) f64WindowSeconds) = true :=
    f64Div_expLe _ _ 36 (-47) h2 hb2 (by omega) (by omega)
  have h4 : f64ExpLe 86 (f64Sub f64One (f64Div (f64Div (f64OfInt elapsed) f64OneBillion) f64WindowSeconds)) = true :=
    f64ExpLe_mono (by omega) (f64Sub_expLe f64One _ 0 84 f64One_expLe h3 (by omega) (by omega))
  have hc_wf : f64Canonical (f64Div (f64Div (f64OfInt elapsed) f64OneBillion) f64WindowSeconds) = true :=
    f64Div_canonical _ _
  have hc_dv : f64Canonical (f64Clamp _ f64Zero f64One) = true :=
    f64Clamp_canonical _ f64Zero f64One (f64Sub_canonical f64One _ f64One_canonical hc_wf)
      f64Zero_canonical f64One_canonical
  exact ⟨hc_wf, f64ExpLe_mono (by omega) h3, hc_dv, f64Clamp_zero_one_finite _,
    f64Clamp_zero_one_nonneg _, f64Clamp_zero_one_expLe _ (f64ExpLe_mono (by omega) h4)⟩

private theorem f64Add_ofNat_lt33_exact (p q : Nat) (hp : p < 2 ^ 32) (hq : q < 2 ^ 32) :
    f64Add (f64OfNat p) (f64OfNat q) = f64OfNat (p + q) := by
  by_cases hp0 : p = 0
  · subst hp0
    by_cases hq0 : q = 0
    · subst hq0; decide
    · obtain ⟨sq, eq, hq_eq, _⟩ := f64OfNat_normal q (by omega) hq
      have h0 : f64OfNat 0 = f64Zero := by decide
      rw [Nat.zero_add, h0, hq_eq]; rfl
  · by_cases hq0 : q = 0
    · subst hq0
      obtain ⟨sp, ep, hp_eq, _⟩ := f64OfNat_normal p (by omega) hp
      have h0 : f64OfNat 0 = f64Zero := by decide
      rw [Nat.add_zero, h0, hp_eq]; rfl
    · obtain ⟨sp, ep, hp_eq, hsp1, hsp2, hep1, hep2⟩ := f64OfNat_normal p (by omega) hp
      obtain ⟨sq, eq, hsq_eq, hsq1, hsq2, heq1, heq2⟩ := f64OfNat_normal q (by omega) hq
      have h253_32 : 2 ^ 32 < two53 := by decide
      have h253_33 : 2 ^ 33 < two53 := by decide
      have hpp := f64OfNat_of_lt53_props p (by omega)
      have hqp := f64OfNat_of_lt53_props q (by omega)
      have hsp := f64OfNat_of_lt53_props (p + q) (by omega)
      have hadd := f64Add_nonneg_props (f64OfNat p) (f64OfNat q) hpp.1 hqp.1
        (f64ExpLe_mono (by omega) hpp.2.2.2.1) (f64ExpLe_mono (by omega) hqp.2.2.2.1) hpp.2.2.1 hqp.2.2.1
      have hsc_sum : f64Scaled1074 (f64Add (f64OfNat p) (f64OfNat q)) = ((p + q : Nat) : Int) * (2 : Int) ^ 1074 := by
        let sa' := if ep < eq then sq else sp
        let ea' := if ep < eq then eq else ep
        let sb' := if ep < eq then sp else sq
        let eb' := if ep < eq then ep else eq
        let va := sa' <<< (ea' - eb').toNat
        have hadd_f : f64Add (.finite false sp ep) (.finite false sq eq) = roundRatio false (va + sb') 1 eb' := by
          unfold f64Add
          dsimp only
          by_cases hlt : ep < eq
          · have hsh : ¬(eq - ep > 60) := by omega
            simp only [sa', ea', sb', eb', va, hlt, ↓reduceIte, hsh, beq_self_eq_true]
          · have hsh : ¬(ep - eq > 60) := by omega
            simp only [sa', ea', sb', eb', va, hlt, ↓reduceIte, hsh, beq_self_eq_true]
        rw [hp_eq, hsq_eq, hadd_f]
        have hord : eb' ≤ ea' ∧ ea' - eb' ≤ 53 ∧ -53 ≤ eb' ∧ eb' ≤ 0 := by
          by_cases hlt : ep < eq
          · simp only [ea', eb', hlt, ↓reduceIte]; omega
          · simp only [ea', eb', hlt, ↓reduceIte]; omega
        have hsa_bd : sa' < two53 := by
          by_cases hlt : ep < eq <;> simp only [sa', hlt, ↓reduceIte] <;> assumption
        have hsb_pos : 0 < sb' := by
          have h252_pos : 0 < two52 := by decide
          by_cases hlt : ep < eq <;> simp only [sb', hlt, ↓reduceIte] <;> omega
        have hva_pos : 0 < va + sb' := Nat.add_pos_right _ hsb_pos
        have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
        have hsc_id : (va + sb') * 2 ^ (eb' + 1074).toNat = (p + q) * 2 ^ 1074 := by
          have h1 : sp * 2 ^ (ep + 1074).toNat = p * 2 ^ 1074 := by
            have := hpp.2.2.2.2; rw [hp_eq] at this
            simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at this
            have hP1 : (sp : Int) * (2 : Int) ^ (ep + 1074).toNat = ((sp * 2 ^ (ep + 1074).toNat : Nat) : Int) := by
              rw [Int.natCast_mul, Int.natCast_pow]; rfl
            have hP2 : (p : Int) * (2 : Int) ^ 1074 = ((p * 2 ^ 1074 : Nat) : Int) := by
              rw [Int.natCast_mul, hpowK 1074]
            rw [hP1, hP2] at this; exact Int.ofNat_inj.mp this
          have h2 : sq * 2 ^ (eq + 1074).toNat = q * 2 ^ 1074 := by
            have := hqp.2.2.2.2; rw [hsq_eq] at this
            simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte] at this
            have hP1 : (sq : Int) * (2 : Int) ^ (eq + 1074).toNat = ((sq * 2 ^ (eq + 1074).toNat : Nat) : Int) := by
              rw [Int.natCast_mul, Int.natCast_pow]; rfl
            have hP2 : (q : Int) * (2 : Int) ^ 1074 = ((q * 2 ^ 1074 : Nat) : Int) := by
              rw [Int.natCast_mul, hpowK 1074]
            rw [hP1, hP2] at this; exact Int.ofNat_inj.mp this
          have hpow : (ea' - eb').toNat + (eb' + 1074).toNat = (ea' + 1074).toNat := by omega
          dsimp only [va]
          rw [Nat.add_mul, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, hpow]
          by_cases hlt : ep < eq
          · simp only [sa', ea', sb', eb', hlt, ↓reduceIte]; rw [h1, h2, Nat.add_mul, Nat.add_comm]
          · simp only [sa', ea', sb', eb', hlt, ↓reduceIte]; rw [h1, h2, Nat.add_mul]
        have hlog : natLog2 (va + sb') ≤ 106 := by
          by_cases hl : 107 ≤ natLog2 (va + sb')
          · exfalso
            have := pow_natLog2_le (va + sb') hva_pos
            have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hl
            have hbd : va + sb' < 2 ^ 107 := by
              dsimp only [va]; rw [Nat.shiftLeft_eq]
              have hsh53 : 2 ^ (ea' - eb').toNat ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              have hsb_lt : sb' < two53 := by
                by_cases hlt : ep < eq <;> simp only [sb', hlt, ↓reduceIte] <;> assumption
              have h1 : sa' * 2 ^ (ea' - eb').toNat < two53 * 2 ^ 53 :=
                Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsa_bd (Nat.pow_pos (by decide : 0 < 2)))
                  (Nat.mul_le_mul_left two53 hsh53)
              have h2106 : two53 * 2 ^ 53 = 2 ^ 106 := by rw [two53_pow_eq, ← Nat.pow_add]
              have h2107 : 2 ^ 106 + 2 ^ 53 < 2 ^ 107 := by decide
              rw [two53_pow_eq] at hsb_lt
              omega
            omega
          · omega
        have hlog1 : natLog2 1 = 0 := by decide
        have hexp : eb' + (natLog2 (va + sb') : Int) - (natLog2 1 : Int) - 51 ≤ 971 := by omega
        by_cases heq : f64Scaled1074 (roundRatio false (va + sb') 1 eb') = ((p + q : Nat) : Int) * (2 : Int) ^ 1074
        · exact heq
        · exfalso
          have hnr := roundRatio_nearest (va + sb') 1 eb' hva_pos (by decide) hexp
            (f64OfNat (p + q)) hsp.1 hsp.2.1 hsp.2.2.1 (by rw [hsp.2.2.2.2]; exact fun h => heq h.symm)
          have hnear := hnr.1
          have hden : scale2Den 1 (eb' + 1074) = 1 := by
            unfold scale2Den; simp only [show eb' + 1074 ≥ 0 by omega, ↓reduceIte]
          have hnum : scale2Num (va + sb') (eb' + 1074) = (p + q) * 2 ^ 1074 := by
            unfold scale2Num; simp only [show eb' + 1074 ≥ 0 by omega, ↓reduceIte]; exact hsc_id
          rw [hden, hnum, hsp.2.2.2.2] at hnear
          have hP : ((p + q : Nat) : Int) * (2 : Int) ^ 1074 = (((p + q) * 2 ^ 1074 : Nat) : Int) := by
            rw [Int.natCast_mul, hpowK 1074]
          rw [Int.natCast_one, Int.mul_one, Int.mul_one, ← hP, Int.sub_self, Int.natAbs_zero, Nat.le_zero] at hnear
          have h0 : f64Scaled1074 (roundRatio false (va + sb') 1 eb') = ((p + q : Nat) : Int) * (2 : Int) ^ 1074 := by
            omega
          exact heq h0
      exact f64Scaled1074_eq_of_pos hadd.1 hsp.1 hadd.2.1 hsp.2.1
        (by rw [hsp.2.2.2.2]; exact Int.mul_pos (by omega) (Int.pow_pos (by omega : (0 : Int) < 2)))
        (by rw [hsc_sum, hsp.2.2.2.2])

theorem getBucketLoad_canonical (b : PermitBucket) (now : Int) :
    f64Canonical (getBucketLoad b now) = true :=
  f64Add_canonical _ _ (f64Mul_canonical _ _) (f64OfNat_canonical _)

theorem getBucketLoad_of_elapsed_le_zero (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hle : now - b.startedAt ≤ 0) (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    getBucketLoad b now = f64OfNat (b.previousCount + b.currentCount) := by
  have hdp := getBucketLoad_decay_props (now - b.startedAt) hel
  have he0_np : f64Scaled1074 (f64OfInt (now - b.startedAt)) ≤ 0 := by
    by_cases hz : now - b.startedAt = 0
    · rw [hz]; decide
    · have hlt : now - b.startedAt < 0 := by omega
      have h0 : f64OfInt (now - b.startedAt) = f64Neg (roundRatio false (now - b.startedAt).natAbs 1 0) := by
        unfold f64OfInt
        have h1 : ¬(now - b.startedAt == 0) := by intro h; simp at h; omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt]
        exact roundRatio_neg _ 1 0
      have hra := roundRatio_scaled1074_error (now - b.startedAt).natAbs 1 0 (by decide)
        (by have := natLog2_lt64 (now - b.startedAt).natAbs hel; omega)
      have hnn := f64Scaled1074_nonneg _ hra.2.1
      rw [h0, f64Neg_scaled1074]; omega
  have he1_dp := f64Div_nonpos_left _ _ (f64OfInt_canonical _) (f64ExpLe_mono (by omega) (f64OfInt_expLe _ hel)) he0_np
    8388608000000000 (-23) f64OneBillion_eval (by decide) (by omega)
  have he2_dp := f64Div_nonpos_left _ _ (f64Div_canonical _ _)
    (by
      have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
        ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
      exact f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe _ hel) hb1 (by omega) (by omega)))
    he1_dp.2 8444249301319680 (-47) f64WindowSeconds_eval (by decide) (by omega)
  have hdv_sc : f64Scaled1074 (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One) =
      (2 : Int) ^ 1074 :=
    f64Clamp_one_sub_nonpos _ hdp.1 hdp.2.1 he2_dp.2
  have hp1074 : 0 < (2 : Int) ^ 1074 := Int.pow_pos (by omega : (0 : Int) < 2)
  have hdv_one : f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One = f64One :=
    f64Scaled1074_eq_of_pos hdp.2.2.1 f64One_canonical hdp.2.2.2.1 (by decide)
      (by rw [f64One_scaled1074]; exact hp1074)
      (by rw [f64One_scaled1074]; exact hdv_sc)
  unfold getBucketLoad
  dsimp only
  rw [hdv_one]
  have hp_lt53 : b.previousCount < two53 := by
    have : 2 ^ 32 < two53 := by decide
    omega
  have hpp := f64OfNat_of_lt53_props b.previousCount hp_lt53
  have hmul_eq : f64Mul (f64OfNat b.previousCount) f64One = f64OfNat b.previousCount := by
    by_cases hp0 : b.previousCount = 0
    · rw [hp0]; decide
    · obtain ⟨sp, ep, hp_eq, hsp1, hsp2, hep1, hep2⟩ := f64OfNat_normal b.previousCount (by omega) hp
      have hm_err := f64Mul_nonneg_scaled1074_error (f64OfNat b.previousCount) f64One hpp.1 f64One_canonical
        (f64ExpLe_mono (by omega) hpp.2.2.2.1) (f64ExpLe_mono (by omega) f64One_expLe) hpp.2.2.1 (by decide)
      have hmul_sc : f64Scaled1074 (f64Mul (f64OfNat b.previousCount) f64One) = (b.previousCount : Int) * (2 : Int) ^ 1074 := by
        by_cases heq : f64Scaled1074 (f64Mul (f64OfNat b.previousCount) f64One) = (b.previousCount : Int) * (2 : Int) ^ 1074
        · exact heq
        · exfalso
          have h252_pos : 0 < two52 := by decide
          have hsp_pos : 0 < sp := by omega
          have hm_eq_rr : f64Mul (f64OfNat b.previousCount) f64One = roundRatio false (sp * two52) 1 (ep + (-52)) := by
            rw [hp_eq]; rfl
          have hnr := roundRatio_nearest (sp * two52) 1 (ep + (-52))
            (Nat.mul_pos hsp_pos (by decide : 0 < two52))
            (by decide)
            (by
              have hlog : natLog2 (sp * two52) ≤ 105 := by
                by_cases hl : 106 ≤ natLog2 (sp * two52)
                · exfalso
                  have := pow_natLog2_le (sp * two52) (Nat.mul_pos hsp_pos (by decide))
                  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hl
                  have hlt1 : sp * two52 < two53 * two53 :=
                    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsp2 (by decide))
                      (Nat.mul_le_mul_left two53 (by decide : two52 ≤ two53))
                  have h2106 : two53 * two53 = 2 ^ 106 := by rw [two53_pow_eq, ← Nat.pow_add]
                  omega
                · omega
              have hlog1 : natLog2 1 = 0 := by decide
              omega)
            (f64OfNat b.previousCount) hpp.1 hpp.2.1 hpp.2.2.1
            (by rw [hpp.2.2.2.2, ← hm_eq_rr]; exact fun h => heq h.symm)
          have hsc_sp : sp * 2 ^ (ep + 1074).toNat = b.previousCount * 2 ^ 1074 := by
            have h1 : f64Scaled1074 (.finite false sp ep) = ((sp * 2 ^ (ep + 1074).toNat : Nat) : Int) := by
              simp only [f64Scaled1074, Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
            have h2 := hpp.2.2.2.2
            rw [hp_eq, h1] at h2
            have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
            have hP : (b.previousCount : Int) * (2 : Int) ^ 1074 = ((b.previousCount * 2 ^ 1074 : Nat) : Int) := by
              rw [Int.natCast_mul, hpowK 1074]
            rw [hP] at h2; exact Int.ofNat_inj.mp h2
          have hpow52 : two52 * 2 ^ (-52 + 1074 : Int).toNat = 2 ^ 1074 := by
            rw [two52_pow_eq, ← Nat.pow_add]
            have h52 : 52 + (-52 + 1074 : Int).toNat = 1074 := by decide
            rw [h52]
          have hex_ge0 : ep + (-52) + 1074 ≥ 0 := by omega
          have hden1 : scale2Den 1 (ep + (-52) + 1074) = 1 := by
            unfold scale2Den; simp only [hex_ge0, ↓reduceIte]
          have hnum1 : scale2Num (sp * two52) (ep + (-52) + 1074) = b.previousCount * 2 ^ 1074 := by
            have hid := scale2_mul_identity_aux sp two52 1074 ep (-52) (by omega) (by omega)
            have h1074 : ((1074 : Nat) : Int) = (1074 : Int) := rfl
            rw [h1074, hden1, Nat.mul_one, hsc_sp, hpow52] at hid
            exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 2)) hid
          have hnear := hnr.1
          rw [hnum1, hden1, Int.natCast_one, Int.mul_one, Int.mul_one, hpp.2.2.2.2] at hnear
          have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
          have hP : (b.previousCount : Int) * (2 : Int) ^ 1074 = ((b.previousCount * 2 ^ 1074 : Nat) : Int) := by
            rw [Int.natCast_mul, hpowK 1074]
          rw [← hP, Int.sub_self, Int.natAbs_zero, Nat.le_zero] at hnear
          have h0 : f64Scaled1074 (roundRatio false (sp * two52) 1 (ep + (-52))) = (b.previousCount : Int) * (2 : Int) ^ 1074 :=
            Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp hnear)
          exact heq (by rw [hm_eq_rr]; exact h0)
      exact f64Scaled1074_eq_of_pos hm_err.1 hpp.1 hm_err.2.1 hpp.2.1
        (by rw [hpp.2.2.2.2]; exact Int.mul_pos (by omega) hp1074)
        (by rw [hmul_sc, hpp.2.2.2.2])
  rw [hmul_eq]
  exact f64Add_ofNat_lt33_exact b.previousCount b.currentCount hp hc

theorem getBucketLoad_of_elapsed_ge_window (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hge : now - b.startedAt ≥ rateLimitWindowNs) (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    getBucketLoad b now = f64OfNat b.currentCount := by
  have hdp := getBucketLoad_decay_props (now - b.startedAt) hel
  have hw_le : f64Le (f64OfInt rateLimitWindowNs) (f64OfInt (now - b.startedAt)) = true :=
    f64OfInt_mono_i64 rateLimitWindowNs (now - b.startedAt) (by decide) hel hge
  have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
    ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
  have hw_nn : f64IsNonNeg (f64OfInt rateLimitWindowNs) = true := by decide
  have hel_nn := f64OfInt_nonneg_i64 (now - b.startedAt) (by simp only [rateLimitWindowNs] at hge; omega) hel
  have h1 := f64Div_nonneg_mono _ _ f64OneBillion (f64OfInt_canonical _) (f64OfInt_canonical _)
    (by rw [f64OneBillion_eval]; decide)
    (f64ExpLe_mono (by omega) (f64OfInt_expLe _ (by decide : rateLimitWindowNs.natAbs < 2 ^ 63)))
    (f64ExpLe_mono (by omega) (f64OfInt_expLe _ hel))
    hw_nn hel_nn 8388608000000000 (-23) f64OneBillion_eval (by decide) (by omega) (by omega) hw_le
  have hdiv1_w_nn : f64IsNonNeg (f64Div (f64OfInt rateLimitWindowNs) f64OneBillion) = true := by decide
  have hdiv1_el_err := f64Div_nonneg_scaled1074_error (f64OfInt (now - b.startedAt)) f64OneBillion
    (f64OfInt_canonical _) (f64ExpLe_mono (by omega) (f64OfInt_expLe _ hel)) hel_nn
    8388608000000000 (-23) f64OneBillion_eval (by rw [f64OneBillion_eval]; decide) (by decide) (by omega) (by omega)
  have h2 := f64Div_nonneg_mono _ _ f64WindowSeconds (f64Div_canonical _ _) (f64Div_canonical _ _)
    (by rw [f64WindowSeconds_eval]; decide)
    (f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe _ (by decide)) hb1 (by omega) (by omega)))
    (f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe _ hel) hb1 (by omega) (by omega)))
    hdiv1_w_nn hdiv1_el_err.2.2.1 8444249301319680 (-47) f64WindowSeconds_eval (by decide) (by omega) (by omega) h1
  have h1eq : f64Div (f64Div (f64OfInt rateLimitWindowNs) f64OneBillion) f64WindowSeconds = f64One := by decide
  rw [h1eq] at h2
  have hsc_one_le : (2 : Int) ^ 1074 ≤
      f64Scaled1074 (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds) := by
    rw [← f64One_scaled1074]
    exact (f64Le_iff_scaled1074 _ _ f64One_canonical hdp.1 (by decide) (f64ExpLe_isFinite hdp.2.1)).mp h2
  have hdv_sc : f64Scaled1074 (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One) = 0 :=
    f64Clamp_one_sub_ge_one _ hdp.1 hdp.2.1 hsc_one_le
  obtain ⟨zneg, hdv_zero⟩ := f64Clamp_zero_eq_of_scaled0 (f64Sub_canonical f64One _ f64One_canonical hdp.1)
    (f64ExpLe_isFinite (f64Sub_expLe f64One _ 0 100 f64One_expLe hdp.2.1 (by omega) (by omega))) hdv_sc
  unfold getBucketLoad
  dsimp only
  rw [hdv_zero]
  have hmul : ∃ mn, f64Mul (f64OfNat b.previousCount) (.zero zneg) = .zero mn := by
    by_cases hp0 : b.previousCount = 0
    · rw [hp0]
      have h0 : f64OfNat 0 = .zero false := by decide
      rw [h0]; exact ⟨false != zneg, rfl⟩
    · obtain ⟨sig, exp, heqp, _⟩ := f64OfNat_normal b.previousCount (by omega) hp
      rw [heqp]; exact ⟨false != zneg, rfl⟩
  obtain ⟨mn, hmul_eq⟩ := hmul
  rw [hmul_eq]
  by_cases hc0 : b.currentCount = 0
  · rw [hc0]
    have h0 : f64OfNat 0 = .zero false := by decide
    rw [h0]
    change F64.zero (mn && false) = F64.zero false
    simp [Bool.and_false]
  · obtain ⟨sig, exp, heqc, _⟩ := f64OfNat_normal b.currentCount (by omega) hc
    rw [heqc]; rfl

private theorem abs_sub_mul_factor (X Y : Int) (c : Nat) :
    (X * (c : Int) - Y * (c : Int)).natAbs = (X - Y).natAbs * c := by
  rw [← Int.sub_mul, Int.natAbs_mul, Int.natAbs_natCast]

private theorem interval_clamp_natAbs_le (x target hi : Int) (ht0 : 0 ≤ target) (hthi : target ≤ hi) :
    (min (max x 0) hi - target).natAbs ≤ (x - target).natAbs := by
  omega

private theorem min_max_mul_nonneg (x hi : Int) (c : Nat) :
    min (max x 0) hi * (c : Int) = min (max (x * (c : Int)) 0) (hi * (c : Int)) := by
  by_cases h0 : x ≤ 0
  · have hxc : x * (c : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h0 (Int.natCast_nonneg c)
    by_cases hhi : 0 ≤ hi
    · have h1 : min (max x 0) hi = 0 := by omega
      have h2 : min (max (x * (c : Int)) 0) (hi * (c : Int)) = 0 := by
        have : 0 ≤ hi * (c : Int) := Int.mul_nonneg hhi (Int.natCast_nonneg c)
        omega
      rw [h1, h2, Int.zero_mul]
    · have h1 : min (max x 0) hi = hi := by omega
      have h2 : min (max (x * (c : Int)) 0) (hi * (c : Int)) = hi * (c : Int) := by
        have : hi * (c : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg c)
        omega
      rw [h1, h2]
  · by_cases hhi : hi ≤ x
    · have h1 : min (max x 0) hi = hi := by omega
      have h2 : min (max (x * (c : Int)) 0) (hi * (c : Int)) = hi * (c : Int) := by
        have hxhi : hi * (c : Int) ≤ x * (c : Int) := Int.mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg c)
        have hx0 : 0 ≤ x * (c : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg c)
        omega
      rw [h1, h2]
    · have h1 : min (max x 0) hi = x := by omega
      have h2 : min (max (x * (c : Int)) 0) (hi * (c : Int)) = x * (c : Int) := by
        have hxhi : x * (c : Int) ≤ hi * (c : Int) := Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg c)
        have hx0 : 0 ≤ x * (c : Int) := Int.mul_nonneg (by omega) (Int.natCast_nonneg c)
        omega
      rw [h1, h2]

private theorem min_max_nonneg_le (x hi : Int) (hhi : 0 ≤ hi) :
    0 ≤ min (max x 0) hi ∧ min (max x 0) hi ≤ hi := by
  omega

private theorem accuracy_chain_aux
    (PN : Nat) (P : Int) (hPN_eq : P = (PN : Int)) (hPN_pos : 0 < PN) (hP_pos : 0 < P)
    (htwo53_PN : two53 ≤ PN) (elN prev curr : Nat)
    (helN_bd : elN < 60000000000) (hp : prev < 2 ^ 32) (hc : curr < 2 ^ 32)
    (s1 s2 sdec sprod sload : Int)
    (hs1_nn : 0 ≤ s1) (hdec_nn : 0 ≤ sdec) (hsprod_nn : 0 ≤ sprod)
    (he1_bound : 2 * two53 * (s1 * (1000000000 * P) - (elN : Int) * P * P).natAbs ≤
      2 * ((elN : Int) * P * P).natAbs + two53 * (1000000000 * P).natAbs)
    (he2_bound : 2 * two53 * (s2 * (60 * P) - s1 * P).natAbs ≤
      2 * (s1 * P).natAbs + two53 * (60 * P).natAbs)
    (hdec_bound : 2 * two53 * (sdec + min (max s2 0) P - P).natAbs ≤ 2 * PN + two53)
    (hdec_le_P : sdec ≤ P)
    (hprod_bound : 2 * two53 * (sprod * P - (prev : Int) * P * sdec).natAbs ≤
      2 * ((prev : Int) * P * sdec).natAbs + two53 * PN)
    (hload_bound : 2 * two53 * (sload - (sprod + (curr : Int) * P)).natAbs ≤
      2 * (sprod + (curr : Int) * P).natAbs + two53) :
    2 ^ 45 * (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs ≤
      (prev + curr + 1) * 60000000000 * PN := by
  have h253_32 : 2 ^ 32 < two53 := by decide
  have herr_e1_cancel : 2 * two53 * (s1 * 1000000000 - (elN : Int) * P).natAbs ≤ 121 * 1000000000 * PN := by
    have h_raw := he1_bound
    have h_lhs : (s1 * (1000000000 * P) - (elN : Int) * P * P).natAbs =
        (s1 * 1000000000 - (elN : Int) * P).natAbs * PN := by
      rw [← Int.mul_assoc, hPN_eq, abs_sub_mul_factor]
    have h_rhs1 : ((elN : Int) * P * P).natAbs = (elN * PN) * PN := by
      rw [hPN_eq]; simp only [← Int.natCast_mul, Int.natAbs_natCast]
    have h_rhs2 : (1000000000 * P).natAbs = 1000000000 * PN := by
      have h1 : (1000000000 : Int) * P = ((1000000000 * PN : Nat) : Int) := by rw [hPN_eq, Int.natCast_mul]; rfl
      rw [h1, Int.natAbs_natCast]
    rw [h_lhs, h_rhs1, h_rhs2] at h_raw
    have h_bd : 2 * (elN * PN) + two53 * 1000000000 ≤ 121 * 1000000000 * PN := by
      have h1 : 2 * (elN * PN) ≤ 120 * 1000000000 * PN := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right PN (by omega : 2 * elN ≤ 120 * 1000000000)
      have h2 : two53 * 1000000000 ≤ 1 * 1000000000 * PN := by
        rw [Nat.one_mul, Nat.mul_comm 1000000000 PN]
        exact Nat.mul_le_mul_right 1000000000 htwo53_PN
      have h3 := Nat.add_le_add h1 h2
      rw [← Nat.add_mul, ← Nat.add_mul] at h3
      exact h3
    have h_tot : 2 * two53 * (s1 * 1000000000 - (elN : Int) * P).natAbs * PN ≤ (121 * 1000000000 * PN) * PN := by
      have hmul_c := Nat.mul_le_mul_right PN h_bd
      have hrw : 2 * (elN * PN * PN) + two53 * (1000000000 * PN) = (2 * (elN * PN) + two53 * 1000000000) * PN := by
        rw [Nat.add_mul, Nat.mul_assoc 2 (elN * PN) PN, Nat.mul_assoc two53 1000000000 PN]
      rw [hrw] at h_raw
      calc 2 * two53 * (s1 * 1000000000 - (elN : Int) * P).natAbs * PN
          = 2 * two53 * ((s1 * 1000000000 - (elN : Int) * P).natAbs * PN) := Nat.mul_assoc _ _ _
        _ ≤ (2 * (elN * PN) + two53 * 1000000000) * PN := h_raw
        _ ≤ (121 * 1000000000 * PN) * PN := hmul_c
    exact Nat.le_of_mul_le_mul_right h_tot hPN_pos
  have hs1_bd : 2 * s1.toNat ≤ 122 * PN := by
    have hdiff_small : (s1 * 1000000000 - (elN : Int) * P).natAbs ≤ 1000000000 * PN := by
      have h253_pos : 121 ≤ 2 * two53 := by decide
      have ha : 121 * (1000000000 * PN) ≤ 2 * two53 * (1000000000 * PN) := Nat.mul_le_mul_right _ h253_pos
      have hb : 2 * two53 * (s1 * 1000000000 - (elN : Int) * P).natAbs ≤ 2 * two53 * (1000000000 * PN) :=
        Nat.le_trans herr_e1_cancel (by rw [Nat.mul_assoc]; exact ha)
      exact Nat.le_of_mul_le_mul_left hb (by decide : 0 < 2 * two53)
    let n1 := s1.toNat
    have hs1_eq : s1 = (n1 : Int) := (Int.toNat_of_nonneg hs1_nn).symm
    have helP : (elN : Int) * P = ((elN * PN : Nat) : Int) := by rw [hPN_eq, ← Int.natCast_mul]
    rw [hs1_eq, helP] at hdiff_small
    have h3 : (2 * n1) * 1000000000 ≤ (122 * PN) * 1000000000 := by
      have hdiffN : n1 * 1000000000 ≤ elN * PN + 1000000000 * PN := by omega
      have h2n : 2 * (n1 * 1000000000) ≤ 2 * (elN * PN + 1000000000 * PN) := Nat.mul_le_mul_left 2 hdiffN
      have h2e : 2 * (elN * PN) ≤ 120 * (1000000000 * PN) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right PN (by omega : 2 * elN ≤ 120 * 1000000000)
      have hsum : 2 * (elN * PN + 1000000000 * PN) ≤ 122 * (1000000000 * PN) := by
        rw [Nat.mul_add]
        have hstep := Nat.add_le_add_right h2e (2 * (1000000000 * PN))
        rwa [← Nat.add_mul] at hstep
      have htot := Nat.le_trans h2n hsum
      rw [← Nat.mul_assoc 2 n1 1000000000] at htot
      rwa [← Nat.mul_assoc 122 1000000000 PN, Nat.mul_right_comm 122 1000000000 PN] at htot
    exact Nat.le_of_mul_le_mul_right h3 (by decide : 0 < 1000000000)
  have herr_e2_step : 2 * two53 * (s2 * 60 - s1).natAbs ≤ 182 * PN := by
    have h_raw := he2_bound
    have h_lhs : (s2 * (60 * P) - s1 * P).natAbs = (s2 * 60 - s1).natAbs * PN := by
      rw [← Int.mul_assoc, hPN_eq, abs_sub_mul_factor]
    let n1 := s1.toNat
    have h_rhs1 : (s1 * P).natAbs = n1 * PN := by
      have hs1_eq : s1 = (n1 : Int) := (Int.toNat_of_nonneg hs1_nn).symm
      rw [hs1_eq, hPN_eq, ← Int.natCast_mul, Int.natAbs_natCast]
    have h_rhs2 : (60 * P).natAbs = 60 * PN := by
      have h1 : (60 : Int) * P = ((60 * PN : Nat) : Int) := by rw [hPN_eq, Int.natCast_mul]; rfl
      rw [h1, Int.natAbs_natCast]
    rw [h_lhs, h_rhs1, h_rhs2] at h_raw
    have h_bd : 2 * n1 + two53 * 60 ≤ 182 * PN := by
      have h60 : two53 * 60 ≤ 60 * PN := by
        rw [Nat.mul_comm 60 PN]; exact Nat.mul_le_mul_right 60 htwo53_PN
      have hsum := Nat.add_le_add hs1_bd h60
      rwa [← Nat.add_mul] at hsum
    have h_tot : 2 * two53 * (s2 * 60 - s1).natAbs * PN ≤ (182 * PN) * PN := by
      have := Nat.mul_le_mul_right PN h_bd
      calc 2 * two53 * (s2 * 60 - s1).natAbs * PN
          = 2 * two53 * ((s2 * 60 - s1).natAbs * PN) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (n1 * PN) + two53 * (60 * PN) := h_raw
        _ = (2 * n1 + two53 * 60) * PN := by rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
        _ ≤ (182 * PN) * PN := this
    exact Nat.le_of_mul_le_mul_right h_tot hPN_pos
  have herr_e2 : 2 * two53 * (s2 * 60000000000 - (elN : Int) * P).natAbs ≤ 303 * 1000000000 * PN := by
    have htri : (s2 * 60000000000 - (elN : Int) * P).natAbs ≤
        (s2 * 60 - s1).natAbs * 1000000000 + (s1 * 1000000000 - (elN : Int) * P).natAbs := by
      have h2 : (s2 * 60 - s1).natAbs * 1000000000 = (s2 * 60000000000 - s1 * 1000000000).natAbs := by
        rw [← abs_sub_mul_factor]
        congr 1; omega
      rw [h2]; omega
    have hmul_tri := Nat.mul_le_mul_left (2 * two53) htri
    rw [Nat.mul_add] at hmul_tri
    have hstep1 := Nat.mul_le_mul_right 1000000000 herr_e2_step
    rw [Nat.mul_assoc] at hstep1
    have hsum := Nat.add_le_add hstep1 herr_e1_cancel
    have hrhs : 182 * PN * 1000000000 + 121 * 1000000000 * PN = 303 * 1000000000 * PN := by
      rw [Nat.mul_right_comm 182 PN 1000000000, ← Nat.add_mul, ← Nat.add_mul]
    rw [hrhs] at hsum
    exact Nat.le_trans hmul_tri hsum
  let clampedE2 := min (max s2 0) P
  have hclamp_err : 2 * two53 * (clampedE2 * 60000000000 - (elN : Int) * P).natAbs ≤ 303 * 1000000000 * PN := by
    have h60n : ((60000000000 : Nat) : Int) = 60000000000 := rfl
    have hcl_eq : clampedE2 * 60000000000 = min (max (s2 * 60000000000) 0) (P * 60000000000) := by
      have h0 := min_max_mul_nonneg s2 P 60000000000
      rwa [h60n] at h0
    have hel_le_P60 : (elN : Int) * P ≤ P * 60000000000 := by
      rw [Int.mul_comm P 60000000000]
      exact Int.mul_le_mul_of_nonneg_right (by omega : (elN : Int) ≤ 60000000000) (Int.le_of_lt hP_pos)
    have hcl_le := interval_clamp_natAbs_le (s2 * 60000000000) ((elN : Int) * P) (P * 60000000000)
      (Int.mul_nonneg (Int.natCast_nonneg elN) (Int.le_of_lt hP_pos)) hel_le_P60
    rw [← hcl_eq] at hcl_le
    exact Nat.le_trans (Nat.mul_le_mul_left (2 * two53) hcl_le) herr_e2
  have hdec_bd : sdec.toNat ≤ PN := by omega
  have herr_dec : 2 * two53 * (sdec * 60000000000 - (60000000000 - (elN : Int)) * P).natAbs ≤
      483 * 1000000000 * PN := by
    have h3P : 2 * PN + two53 ≤ 3 * PN := by omega
    have hd_step : 2 * two53 * (sdec + clampedE2 - P).natAbs ≤ 3 * PN := Nat.le_trans hdec_bound h3P
    have hmul60 : (sdec + clampedE2 - P).natAbs * 60000000000 =
        ((sdec + clampedE2) * 60000000000 - P * 60000000000).natAbs := by
      rw [← abs_sub_mul_factor]; rfl
    have htri : (sdec * 60000000000 - (60000000000 - (elN : Int)) * P).natAbs ≤
        ((sdec + clampedE2) * 60000000000 - P * 60000000000).natAbs +
        (clampedE2 * 60000000000 - (elN : Int) * P).natAbs := by
      have : sdec * 60000000000 - (60000000000 - (elN : Int)) * P =
          ((sdec + clampedE2) * 60000000000 - P * 60000000000) -
          (clampedE2 * 60000000000 - (elN : Int) * P) := by
        rw [Int.add_mul, Int.sub_mul]; omega
      rw [this]; omega
    rw [← hmul60] at htri
    have hmul_tri := Nat.mul_le_mul_left (2 * two53) htri
    rw [Nat.mul_add] at hmul_tri
    have hstep1 := Nat.mul_le_mul_right 60000000000 hd_step
    rw [Nat.mul_assoc] at hstep1
    have hsum := Nat.add_le_add hstep1 hclamp_err
    have hrhs : 3 * PN * 60000000000 + 303 * 1000000000 * PN = 483 * 1000000000 * PN := by
      rw [Nat.mul_right_comm 3 PN 60000000000, ← Nat.add_mul]
    rw [hrhs] at hsum
    exact Nat.le_trans hmul_tri hsum
  have herr_prod_step : 2 * two53 * (sprod - (prev : Int) * sdec).natAbs ≤ (2 * prev + 1) * PN := by
    have h_raw := hprod_bound
    have h_lhs : (sprod * P - (prev : Int) * P * sdec).natAbs = (sprod - (prev : Int) * sdec).natAbs * PN := by
      have : (prev : Int) * P * sdec = ((prev : Int) * sdec) * P := by rw [Int.mul_right_comm]
      rw [this, hPN_eq, abs_sub_mul_factor]
    let nd := sdec.toNat
    have h_rhs1 : ((prev : Int) * P * sdec).natAbs = (prev * nd) * PN := by
      have hd_eq : sdec = (nd : Int) := (Int.toNat_of_nonneg hdec_nn).symm
      rw [hd_eq, hPN_eq, Int.mul_right_comm, ← Int.natCast_mul, ← Int.natCast_mul, Int.natAbs_natCast]
    rw [h_lhs, h_rhs1] at h_raw
    have h_bd : 2 * (prev * nd) + two53 ≤ (2 * prev + 1) * PN := by
      have hm1 : 2 * (prev * nd) ≤ 2 * (prev * PN) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left prev hdec_bd)
      rw [← Nat.mul_assoc] at hm1
      have h2p : (2 * prev + 1) * PN = 2 * (prev * PN) + PN := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hsum := Nat.add_le_add hm1 htwo53_PN
      rw [← h2p, Nat.mul_assoc 2 prev nd] at hsum
      exact hsum
    have h_tot : 2 * two53 * (sprod - (prev : Int) * sdec).natAbs * PN ≤ ((2 * prev + 1) * PN) * PN := by
      have := Nat.mul_le_mul_right PN h_bd
      calc 2 * two53 * (sprod - (prev : Int) * sdec).natAbs * PN
          = 2 * two53 * ((sprod - (prev : Int) * sdec).natAbs * PN) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (prev * nd * PN) + two53 * PN := h_raw
        _ = (2 * (prev * nd) + two53) * PN := by rw [Nat.add_mul, ← Nat.mul_assoc]
        _ ≤ ((2 * prev + 1) * PN) * PN := this
    exact Nat.le_of_mul_le_mul_right h_tot hPN_pos
  have hsprod_bd : sprod.toNat ≤ (prev + 1) * PN := by
    have hle1 : (sprod - (prev : Int) * sdec).natAbs ≤ PN := by
      have h1 : (2 * prev + 1) * PN ≤ (2 * two53) * PN := Nat.mul_le_mul_right PN (by omega)
      have h2 := Nat.le_trans herr_prod_step h1
      exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2 * two53)
    let np := sprod.toNat
    let nd := sdec.toNat
    have hp_eq : sprod = (np : Int) := (Int.toNat_of_nonneg hsprod_nn).symm
    have hd_eq : sdec = (nd : Int) := (Int.toNat_of_nonneg hdec_nn).symm
    rw [hp_eq, hd_eq, ← Int.natCast_mul] at hle1
    have h2 : np ≤ prev * nd + PN := by omega
    have h3 : prev * nd ≤ prev * PN := Nat.mul_le_mul_left _ hdec_bd
    have h4p : (prev + 1) * PN = prev * PN + PN := by rw [Nat.add_mul, Nat.one_mul]
    rw [h4p]
    exact Nat.le_trans h2 (Nat.add_le_add_right h3 PN)
  have herr_prod : 2 * two53 * (sprod * 60000000000 - (prev : Int) * ((60000000000 - (elN : Int)) * P)).natAbs ≤
      (603 * prev + 60) * 1000000000 * PN := by
    have htri : (sprod * 60000000000 - (prev : Int) * ((60000000000 - (elN : Int)) * P)).natAbs ≤
        (sprod - (prev : Int) * sdec).natAbs * 60000000000 +
        prev * (sdec * 60000000000 - (60000000000 - (elN : Int)) * P).natAbs := by
      have h1 : (sprod - (prev : Int) * sdec).natAbs * 60000000000 =
          (sprod * 60000000000 - (prev : Int) * (sdec * 60000000000)).natAbs := by
        have h60n : ((60000000000 : Nat) : Int) = 60000000000 := rfl
        rw [← abs_sub_mul_factor, h60n]
        congr 1; rw [Int.mul_assoc]
      have h2 : prev * (sdec * 60000000000 - (60000000000 - (elN : Int)) * P).natAbs =
          ((prev : Int) * (sdec * 60000000000) - (prev : Int) * ((60000000000 - (elN : Int)) * P)).natAbs := by
        rw [← Int.mul_sub, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
      rw [h1, h2]; omega
    have hmul_tri := Nat.mul_le_mul_left (2 * two53) htri
    rw [Nat.mul_add] at hmul_tri
    have hstep1 := Nat.mul_le_mul_right 60000000000 herr_prod_step
    rw [Nat.mul_assoc] at hstep1
    have hstep2 := Nat.mul_le_mul_left prev herr_dec
    rw [Nat.mul_left_comm] at hstep2
    have hsum := Nat.add_le_add hstep1 hstep2
    have hrhs : (2 * prev + 1) * PN * 60000000000 + prev * (483 * 1000000000 * PN) =
        (603 * prev + 60) * 1000000000 * PN := by
      rw [Nat.mul_right_comm (2 * prev + 1) PN 60000000000, ← Nat.mul_assoc prev (483 * 1000000000) PN, ← Nat.add_mul]
      exact congrArg (· * PN) (by omega)
    rw [hrhs] at hsum
    exact Nat.le_trans hmul_tri hsum
  have herr_load_step : 2 * two53 * (sload - (sprod + (curr : Int) * P)).natAbs ≤
      (2 * prev + 2 * curr + 3) * PN := by
    have h_raw := hload_bound
    let np := sprod.toNat
    have h_sum_abs : (sprod + (curr : Int) * P).natAbs = (np + curr * PN) := by
      have hp_eq : sprod = (np : Int) := (Int.toNat_of_nonneg hsprod_nn).symm
      rw [hp_eq, hPN_eq, ← Int.natCast_mul, ← Int.natCast_add, Int.natAbs_natCast]
    rw [h_sum_abs] at h_raw
    have h_bd : 2 * (np + curr * PN) + two53 ≤ (2 * prev + 2 * curr + 3) * PN := by
      have hnp' : np + curr * PN ≤ (prev + 1) * PN + curr * PN := Nat.add_le_add_right hsprod_bd _
      have h2np := Nat.mul_le_mul_left 2 hnp'
      have h23 := Nat.add_le_add h2np htwo53_PN
      have hrw : 2 * ((prev + 1) * PN + curr * PN) + PN = (2 * prev + 2 * curr + 3) * PN := by
        rw [← Nat.add_mul, ← Nat.mul_assoc]
        have heq : 2 * prev + 2 * curr + 3 = 2 * (prev + 1 + curr) + 1 := by omega
        rw [heq, Nat.add_mul, Nat.one_mul]
      rw [hrw] at h23
      exact h23
    exact Nat.le_trans h_raw h_bd
  have herr_total : 2 * two53 * (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs ≤
      13 * ((prev + curr + 1) * 60000000000 * PN) := by
    have htri : (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs ≤
        (sload - (sprod + (curr : Int) * P)).natAbs * 60000000000 +
        (sprod * 60000000000 - (prev : Int) * ((60000000000 - (elN : Int)) * P)).natAbs := by
      have h1 : (sload - (sprod + (curr : Int) * P)).natAbs * 60000000000 =
          (sload * 60000000000 - (sprod * 60000000000 + (curr : Int) * 60000000000 * P)).natAbs := by
        have h60n : ((60000000000 : Nat) : Int) = 60000000000 := rfl
        rw [← abs_sub_mul_factor, h60n]
        congr 1; rw [Int.add_mul, Int.mul_right_comm (curr : Int) P 60000000000]
      rw [h1]
      have h2 : ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P =
          (prev : Int) * ((60000000000 - (elN : Int)) * P) + (curr : Int) * 60000000000 * P := by
        rw [Int.add_mul, Int.mul_assoc]
      rw [h2]; omega
    have hmul_tri := Nat.mul_le_mul_left (2 * two53) htri
    rw [Nat.mul_add] at hmul_tri
    have hstep1 := Nat.mul_le_mul_right 60000000000 herr_load_step
    rw [Nat.mul_assoc] at hstep1
    have hsum := Nat.add_le_add hstep1 herr_prod
    have h60 : (2 * prev + 2 * curr + 3) * 60000000000 + (603 * prev + 60) * 1000000000 ≤
        13 * ((prev + curr + 1) * 60000000000) := by
      omega
    have hmul_p := Nat.mul_le_mul_right PN h60
    rw [Nat.add_mul, Nat.mul_right_comm (2 * prev + 2 * curr + 3) 60000000000 PN,
      Nat.mul_assoc 13 _ PN] at hmul_p
    exact Nat.le_trans hmul_tri (Nat.le_trans hsum hmul_p)
  have h13_le : 13 * 2 ^ 45 ≤ 2 * two53 := by decide
  have hfinal : 13 * (2 ^ 45 * (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs) ≤
      13 * ((prev + curr + 1) * 60000000000 * PN) := by
    have hm1 : 13 * (2 ^ 45 * (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs) =
        (13 * 2 ^ 45) * (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs :=
      (Nat.mul_assoc _ _ _).symm
    have hm2 := Nat.mul_le_mul_right (sload * 60000000000 - ((prev : Int) * (60000000000 - (elN : Int)) + (curr : Int) * 60000000000) * P).natAbs h13_le
    rw [hm1]
    exact Nat.le_trans hm2 herr_total
  exact Nat.le_of_mul_le_mul_left hfinal (by decide : 0 < 13)

theorem getBucketLoad_accuracy (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hel : (now - b.startedAt).natAbs < 2 ^ 63) :
    2 ^ 45 * (f64Scaled1074 (getBucketLoad b now) * rateLimitWindowNs - exactBucketLoadNum b now * (2 : Int) ^ 1074).natAbs ≤
      (b.previousCount + b.currentCount + 1) * rateLimitWindowNs.toNat * 2 ^ 1074 := by
  have h253_32 : 2 ^ 32 < two53 := by decide
  have h253_33 : 2 ^ 33 < two53 := by decide
  by_cases hle0 : now - b.startedAt ≤ 0
  · rw [getBucketLoad_of_elapsed_le_zero b now hp hc hle0 hel]
    rw [(f64OfNat_of_lt53_props (b.previousCount + b.currentCount) (by omega)).2.2.2.2]
    unfold exactBucketLoadNum
    dsimp only
    simp only [hle0, ↓reduceIte]
    have hzero : ((b.previousCount + b.currentCount : Nat) : Int) * (2 : Int) ^ 1074 * rateLimitWindowNs -
        ((b.previousCount : Int) + (b.currentCount : Int)) * rateLimitWindowNs * (2 : Int) ^ 1074 = 0 := by
      have hcast : ((b.previousCount + b.currentCount : Nat) : Int) = (b.previousCount : Int) + (b.currentCount : Int) :=
        Int.natCast_add _ _
      rw [hcast, Int.mul_right_comm]
      omega
    rw [hzero, Int.natAbs_zero, Nat.mul_zero]
    exact Nat.zero_le _
  · by_cases hgeW : now - b.startedAt ≥ rateLimitWindowNs
    · rw [getBucketLoad_of_elapsed_ge_window b now hp hc hgeW hel]
      rw [(f64OfNat_of_lt53_props b.currentCount (by omega)).2.2.2.2]
      unfold exactBucketLoadNum
      dsimp only
      have hnle : ¬(now - b.startedAt ≤ 0) := hle0
      simp only [hnle, ↓reduceIte, hgeW]
      have hzero : (b.currentCount : Int) * (2 : Int) ^ 1074 * rateLimitWindowNs -
          (b.currentCount : Int) * rateLimitWindowNs * (2 : Int) ^ 1074 = 0 := by
        rw [Int.mul_right_comm]; omega
      rw [hzero, Int.natAbs_zero, Nat.mul_zero]
      exact Nat.zero_le _
    · have h0_lt : 0 < now - b.startedAt := by omega
      have hlt_W : now - b.startedAt < rateLimitWindowNs := by omega
      have hel_exact : (now - b.startedAt).natAbs < two53 := by
        have : rateLimitWindowNs < two53 := by decide
        omega
      let el : Int := now - b.startedAt
      let elN : Nat := el.toNat
      have hel_eq : el = (elN : Int) := (Int.toNat_of_nonneg (by omega)).symm
      have helN_bd : elN < 60000000000 := by simp only [rateLimitWindowNs] at hlt_W; omega
      have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
      have hPN_eq : ((2 : Int) ^ 1074) = ((2 ^ 1074 : Nat) : Int) := (hpowK 1074).symm
      have hpowK_pos : ∀ K : Nat, 0 < 2 ^ K := fun K => Nat.pow_pos (by decide : 0 < 2)
      have hPN_pos := hpowK_pos 1074
      have hP_pos : (0 : Int) < (2 : Int) ^ 1074 := by
        rw [hPN_eq]; exact Int.natCast_pos.mpr hPN_pos
      have hpow53 : ∀ K : Nat, 53 ≤ K → two53 ≤ 2 ^ K := fun K hK => by
        rw [two53_pow_eq]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hK
      have htwo53_PN := hpow53 1074 (by decide)
      let e0 := f64OfInt el
      let e1 := f64Div e0 f64OneBillion
      let e2 := f64Div e1 f64WindowSeconds
      let dec := f64Clamp (f64Sub f64One e2) f64Zero f64One
      let prod := f64Mul (f64OfNat b.previousCount) dec
      let load := f64Add prod (f64OfNat b.currentCount)
      have he0_canon : f64Canonical e0 = true := f64OfInt_canonical el
      have he0_exp : f64ExpLe 500 e0 = true := f64ExpLe_mono (by omega) (f64OfInt_expLe el hel)
      have he0_nn : f64IsNonNeg e0 = true := f64OfInt_nonneg_i64 el (by omega) hel
      have he0_sc : f64Scaled1074 e0 = el * (2 : Int) ^ 1074 := f64OfInt_scaled1074 el hel_exact
      have he1_err := f64Div_nonneg_scaled1074_error e0 f64OneBillion he0_canon he0_exp he0_nn
        8388608000000000 (-23) f64OneBillion_eval (by rw [f64OneBillion_eval]; decide) (by decide) (by omega) (by omega)
      have hs1_nn : 0 ≤ f64Scaled1074 e1 := f64Scaled1074_nonneg _ he1_err.2.2.1
      have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
        ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
      have he1_exp : f64ExpLe 500 e1 = true :=
        f64ExpLe_mono (by omega) (f64Div_expLe e0 f64OneBillion 12 (-23) (f64OfInt_expLe el hel) hb1 (by omega) (by omega))
      have he2_err := f64Div_nonneg_scaled1074_error e1 f64WindowSeconds he1_err.1 he1_exp he1_err.2.2.1
        8444249301319680 (-47) f64WindowSeconds_eval (by rw [f64WindowSeconds_eval]; decide) (by decide) (by omega) (by omega)
      have hdp := getBucketLoad_decay_props el hel
      have hdec_err := f64Clamp_one_sub_scaled1074_error e2 hdp.1 hdp.2.1
      have hdec_bounds : 0 ≤ f64Scaled1074 dec ∧ f64Scaled1074 dec ≤ (2 : Int) ^ 1074 := by
        have h1 : f64Scaled1074 (f64Clamp (f64Sub f64One e2) f64Zero f64One) =
            min (max (f64Scaled1074 (f64Sub f64One e2)) 0) ((2 : Int) ^ 1074) :=
          f64Clamp_zero_one_scaled1074 _
            (f64Sub_canonical f64One e2 f64One_canonical hdp.1)
            (f64ExpLe_isFinite (f64Sub_expLe f64One e2 0 100 f64One_expLe hdp.2.1 (by omega) (by omega)))
        have h1' : f64Scaled1074 dec = min (max (f64Scaled1074 (f64Sub f64One e2)) 0) ((2 : Int) ^ 1074) := h1
        rw [h1']
        exact min_max_nonneg_le _ _ (Int.le_of_lt hP_pos)
      have hpp := f64OfNat_of_lt53_props b.previousCount (by omega)
      have hcp := f64OfNat_of_lt53_props b.currentCount (by omega)
      have hprod_err := f64Mul_nonneg_scaled1074_error (f64OfNat b.previousCount) dec hpp.1 hdp.2.2.1
        (f64ExpLe_mono (by omega) hpp.2.2.2.1) (f64ExpLe_mono (by omega) hdp.2.2.2.2.2) hpp.2.2.1 hdp.2.2.2.2.1
      have hsprod_nn : 0 ≤ f64Scaled1074 prod := f64Scaled1074_nonneg _ hprod_err.2.2.1
      have hprod_exp300 : f64ExpLe 300 prod = true :=
        f64ExpLe_mono (by omega) (f64Mul_expLe (f64OfNat b.previousCount) dec 52 0 hpp.2.2.2.1 hdp.2.2.2.2.2 (by omega) (by omega))
      have hload_props := f64Add_nonneg_props prod (f64OfNat b.currentCount) hprod_err.1 hcp.1
        hprod_exp300 (f64ExpLe_mono (by omega) hcp.2.2.2.1) hprod_err.2.2.1 hcp.2.2.1
      have he1_b := he1_err.2.2.2
      rw [f64OneBillion_scaled1074, he0_sc, hel_eq] at he1_b
      have he2_b := he2_err.2.2.2
      rw [f64WindowSeconds_scaled1074] at he2_b
      have hprod_b := hprod_err.2.2.2
      rw [hpp.2.2.2.2] at hprod_b
      have hload_b := hload_props.2.2.2.2.2
      rw [hcp.2.2.2.2] at hload_b
      have hres := accuracy_chain_aux (2 ^ 1074) ((2 : Int) ^ 1074) hPN_eq hPN_pos hP_pos htwo53_PN
        elN b.previousCount b.currentCount helN_bd hp hc
        (f64Scaled1074 e1) (f64Scaled1074 e2) (f64Scaled1074 dec) (f64Scaled1074 prod) (f64Scaled1074 load)
        hs1_nn hdec_bounds.1 hsprod_nn he1_b he2_b hdec_err hdec_bounds.2 hprod_b hload_b
      have hex_eq : exactBucketLoadNum b now =
          (b.previousCount : Int) * (60000000000 - (elN : Int)) + (b.currentCount : Int) * 60000000000 := by
        unfold exactBucketLoadNum rateLimitWindowNs
        dsimp only
        have hnle : ¬(now - b.startedAt ≤ 0) := hle0
        have hnge : ¬(now - b.startedAt ≥ 60000000000) := hgeW
        simp only [hnle, ↓reduceIte, hnge]
        rw [← hel_eq]
      rw [hex_eq]
      exact hres

private theorem abs_sub_lt_order_lt (L E R : Int) (h1 : E < R) (h2 : (L - E).natAbs < (E - R).natAbs) : L < R := by
  omega

private theorem abs_sub_lt_order_gt (L E R : Int) (h1 : R < E) (h2 : (L - E).natAbs < (E - R).natAbs) : R < L := by
  omega

theorem admitBucket_agrees_with_exact_outside_margin (b : PermitBucket) (now permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hle : b.startedAt ≤ now) (_hel : now - b.startedAt < 2 ^ 63)
    (hmargin : ((advanceBucket b now).previousCount + (advanceBucket b now).currentCount + 1) * rateLimitWindowNs.toNat <
      2 ^ 45 * (exactBucketLoadNum (advanceBucket b now) now - permits * rateLimitWindowNs).natAbs) :
    (admitBucket b now permits).2.admitted = exactBucketAdmits (advanceBucket b now) now permits := by
  let b1 := advanceBucket b now
  have hb1_p : b1.previousCount < 2 ^ 32 := by
    unfold b1 advanceBucket; dsimp only
    split
    · dsimp only; omega
    · split
      · dsimp only; exact hc
      · exact hp
  have hb1_c : b1.currentCount < 2 ^ 32 := by
    unfold b1 advanceBucket; dsimp only
    split
    · dsimp only; omega
    · split
      · dsimp only; omega
      · exact hc
  have hb1_el : (now - b1.startedAt).natAbs < 2 ^ 63 := by
    have ⟨h0, h1⟩ := advanceBucket_elapsed_lt_window b now hle
    have h0' : 0 ≤ now - b1.startedAt := h0
    have h1' : now - b1.startedAt < rateLimitWindowNs := h1
    have hW63 : rateLimitWindowNs < 2 ^ 63 := by decide
    omega
  have hacc := getBucketLoad_accuracy b1 now hb1_p hb1_c hb1_el
  have hload_c : f64Canonical (getBucketLoad b1 now) = true := getBucketLoad_canonical b1 now
  have hload_f : f64IsFinite (getBucketLoad b1 now) = true := getBucketLoad_finite b1 now hb1_p hb1_c hb1_el
  have hperm_lt53 : permits.natAbs < two53 := by
    have : 2 ^ 31 < two53 := by decide
    omega
  have hperm_c : f64Canonical (f64OfInt permits) = true := f64OfInt_canonical permits
  have hperm_f : f64IsFinite (f64OfInt permits) = true := f64ExpLe_isFinite (f64OfInt_expLe permits (by omega))
  have hperm_sc : f64Scaled1074 (f64OfInt permits) = permits * (2 : Int) ^ 1074 := f64OfInt_scaled1074 permits hperm_lt53
  have hpowK_pos : ∀ K : Nat, 0 < 2 ^ K := fun K => Nat.pow_pos (by decide : 0 < 2)
  have hP_pos := hpowK_pos 1074
  have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
  have hP_cast_eq := hpowK 1074
  have hmargin' : (b1.previousCount + b1.currentCount + 1) * rateLimitWindowNs.toNat <
      2 ^ 45 * (exactBucketLoadNum b1 now - permits * rateLimitWindowNs).natAbs := hmargin
  have hmulP : (b1.previousCount + b1.currentCount + 1) * rateLimitWindowNs.toNat * 2 ^ 1074 <
      2 ^ 45 * ((exactBucketLoadNum b1 now - permits * rateLimitWindowNs).natAbs * 2 ^ 1074) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hmargin' hP_pos
    exact Nat.lt_of_lt_of_eq h1 (Nat.mul_assoc _ _ _)
  have hcmp_abs : (f64Scaled1074 (getBucketLoad b1 now) * rateLimitWindowNs - exactBucketLoadNum b1 now * (2 : Int) ^ 1074).natAbs <
      (exactBucketLoadNum b1 now * (2 : Int) ^ 1074 - permits * rateLimitWindowNs * (2 : Int) ^ 1074).natAbs := by
    have hP_cast : (exactBucketLoadNum b1 now - permits * rateLimitWindowNs).natAbs * 2 ^ 1074 =
        (exactBucketLoadNum b1 now * (2 : Int) ^ 1074 - permits * rateLimitWindowNs * (2 : Int) ^ 1074).natAbs := by
      rw [← hP_cast_eq, ← abs_sub_mul_factor]
    rw [← hP_cast]
    have hlt := Nat.lt_of_le_of_lt hacc hmulP
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hW_pos : (0 : Int) < rateLimitWindowNs := by decide
  have hP_i_pos : (0 : Int) < (2 : Int) ^ 1074 := by rw [← hP_cast_eq]; exact Int.natCast_pos.mpr hP_pos
  unfold admitBucket exactBucketAdmits
  dsimp only
  by_cases hex : exactBucketLoadNum b1 now < permits * rateLimitWindowNs
  · have hstrict : f64Scaled1074 (getBucketLoad b1 now) * rateLimitWindowNs < permits * rateLimitWindowNs * (2 : Int) ^ 1074 :=
      abs_sub_lt_order_lt _ _ _ (Int.mul_lt_mul_of_pos_right hex hP_i_pos) hcmp_abs
    have hnot_le : ¬(permits * (2 : Int) ^ 1074 ≤ f64Scaled1074 (getBucketLoad b1 now)) := by
      intro hle'
      have h1 := Int.mul_le_mul_of_nonneg_right hle' (Int.le_of_lt hW_pos)
      rw [Int.mul_right_comm] at h1
      exact Int.not_le.mpr hstrict h1
    have hle_false : f64Le (f64OfInt permits) (getBucketLoad b1 now) = false := by
      by_cases ht : f64Le (f64OfInt permits) (getBucketLoad b1 now) = true
      · rw [f64Le_iff_scaled1074 _ _ hperm_c hload_c hperm_f hload_f, hperm_sc] at ht
        exact absurd ht hnot_le
      · exact Bool.eq_false_iff.mpr ht
    have h1 : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b now) now) = false := hle_false
    have hex' : exactBucketLoadNum (advanceBucket b now) now < permits * rateLimitWindowNs := hex
    simp [hex', h1]
  · have hex_gt : permits * rateLimitWindowNs < exactBucketLoadNum b1 now := by
      have hnz : exactBucketLoadNum b1 now ≠ permits * rateLimitWindowNs := by
        intro heq; rw [heq, Int.sub_self, Int.natAbs_zero, Nat.mul_zero] at hmargin; omega
      omega
    have hge_load : permits * rateLimitWindowNs * (2 : Int) ^ 1074 < f64Scaled1074 (getBucketLoad b1 now) * rateLimitWindowNs :=
      abs_sub_lt_order_gt _ _ _ (Int.mul_lt_mul_of_pos_right hex_gt hP_i_pos) hcmp_abs
    have hle_perm : permits * (2 : Int) ^ 1074 ≤ f64Scaled1074 (getBucketLoad b1 now) := by
      by_cases hlt : f64Scaled1074 (getBucketLoad b1 now) < permits * (2 : Int) ^ 1074
      · exfalso
        have h1 := Int.mul_lt_mul_of_pos_right hlt hW_pos
        rw [Int.mul_right_comm] at h1
        exact Int.lt_asymm hge_load h1
      · exact Int.not_lt.mp hlt
    have hle_true : f64Le (f64OfInt permits) (getBucketLoad b1 now) = true := by
      rw [f64Le_iff_scaled1074 _ _ hperm_c hload_c hperm_f hload_f, hperm_sc]
      exact hle_perm
    have h1 : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b now) now) = true := hle_true
    have hnot_ex : ¬(exactBucketLoadNum (advanceBucket b now) now < permits * rateLimitWindowNs) := hex
    simp [hnot_ex, h1]

private theorem boundary_witness_lt_one_aux
    (Q PN : Nat) (hPN_def : PN = 2 ^ 55 * Q) (P : Int) (hP_eq : P = (PN : Int)) (hQ_pos : two53 < 8 * Q)
    (sprod sload : Int) (hsprod_nn : 0 ≤ sprod)
    (hprod_b : 2 * two53 * (sprod * P - 5 * 7205759403792792 * (Q : Int) * P).natAbs ≤
      2 * (5 * 7205759403792792 * (Q : Int) * P).natAbs + two53 * PN)
    (hload_b : 2 * two53 * (sload - sprod).natAbs ≤ 2 * sprod.natAbs + two53) :
    sload < P := by
  have hPN_pos : 0 < PN := by rw [hPN_def]; omega
  have h2_55n : (2 ^ 55 : Nat) = 36028797018963968 := by decide
  have h5_mul : (5 : Int) * 7205759403792792 = 36028797018963960 := by decide
  have h5_mulN : (5 : Int) * 7205759403792792 = ((36028797018963960 : Nat) : Int) := by decide
  have herr_prod : (sprod - 36028797018963960 * (Q : Int)).natAbs < 4 * Q := by
    have h_raw := hprod_b
    have h_lhs : (sprod * P - 5 * 7205759403792792 * (Q : Int) * P).natAbs =
        (sprod - 36028797018963960 * (Q : Int)).natAbs * PN := by
      rw [h5_mul, hP_eq, abs_sub_mul_factor]
    have h_rhs : (5 * 7205759403792792 * (Q : Int) * P).natAbs = (36028797018963960 * Q) * PN := by
      rw [h5_mulN, hP_eq, ← Int.natCast_mul, ← Int.natCast_mul, Int.natAbs_natCast]
    rw [h_lhs, h_rhs] at h_raw
    have h_bd : 2 * (36028797018963960 * Q) + two53 < 2 * two53 * (4 * Q) := by
      have h2 : two53 = 9007199254740992 := by decide
      rw [h2]; rw [h2] at hQ_pos; omega
    have h_mul : 2 * two53 * (sprod - 36028797018963960 * (Q : Int)).natAbs * PN < (2 * two53 * (4 * Q)) * PN := by
      have hm := Nat.mul_lt_mul_of_pos_right h_bd hPN_pos
      calc 2 * two53 * (sprod - 36028797018963960 * (Q : Int)).natAbs * PN
          = 2 * two53 * ((sprod - 36028797018963960 * (Q : Int)).natAbs * PN) := Nat.mul_assoc _ _ _
        _ ≤ 2 * (36028797018963960 * Q * PN) + two53 * PN := h_raw
        _ = (2 * (36028797018963960 * Q) + two53) * PN := by
            rw [Nat.add_mul, ← Nat.mul_assoc 2]
        _ < (2 * two53 * (4 * Q)) * PN := hm
    have hlt_pn := Nat.lt_of_mul_lt_mul_right h_mul
    exact Nat.lt_of_mul_lt_mul_left hlt_pn
  have hsprod_lt : sprod < P - 4 * (Q : Int) := by
    have hP_val : P = 36028797018963968 * (Q : Int) := by
      rw [hP_eq, hPN_def, Int.natCast_mul, h2_55n]; rfl
    omega
  have herr_add : (sload - sprod).natAbs < 4 * Q := by
    have hsp_abs : sprod.natAbs = sprod.toNat := by omega
    have h_bd : 2 * sprod.natAbs + two53 < 2 * two53 * (4 * Q) := by
      have hP_val : P = 36028797018963968 * (Q : Int) := by
        rw [hP_eq, hPN_def, Int.natCast_mul, h2_55n]; rfl
      have h2 : two53 = 9007199254740992 := by decide
      rw [h2]; rw [h2] at hQ_pos; omega
    have hlt := Nat.lt_of_le_of_lt hload_b h_bd
    exact Nat.lt_of_mul_lt_mul_left hlt
  omega

theorem admitBucket_boundary_rounding_diverges :
    let b : PermitBucket := { startedAt := 1000000000000, previousCount := 5, currentCount := 0 }
    let now : Int := 1048000000000
    (admitBucket b now 1).2.admitted = true ∧
    exactBucketAdmits b now 1 = false := by
  have h0 : f64OfInt 48000000000 = .finite false 6291456000000000 (-17) := by decide
  have h1 : f64Div (.finite false 6291456000000000 (-17)) f64OneBillion = .finite false 6755399441055744 (-47) := by decide
  have h2 : f64Div (.finite false 6755399441055744 (-47)) f64WindowSeconds = .finite false 7205759403792794 (-53) := by decide
  have hs : f64Sub f64One (.finite false 7205759403792794 (-53)) = .finite false 7205759403792792 (-55) := by decide
  have hd : f64Clamp (.finite false 7205759403792792 (-55)) f64Zero f64One = .finite false 7205759403792792 (-55) := by decide
  have hadv : advanceBucket { startedAt := 1000000000000, previousCount := 5, currentCount := 0 } 1048000000000 =
      { startedAt := 1000000000000, previousCount := 5, currentCount := 0 } := by decide
  have hex : exactBucketAdmits { startedAt := 1000000000000, previousCount := 5, currentCount := 0 } 1048000000000 1 = false := by decide
  have hsub : (1048000000000 : Int) - 1000000000000 = 48000000000 := by decide
  have hd_canon : f64Canonical (.finite false 7205759403792792 (-55)) = true := by decide
  have h5_props := f64OfNat_of_lt53_props 5 (by decide)
  have h0_props := f64OfNat_of_lt53_props 0 (by decide)
  have h1_props := f64OfNat_of_lt53_props 1 (by decide)
  have h1_eq_ofNat : f64OfInt 1 = f64OfNat 1 := by decide
  let dec := F64.finite false 7205759403792792 (-55)
  let prod := f64Mul (f64OfNat 5) dec
  let load := f64Add prod (f64OfNat 0)
  have hprod_err := f64Mul_nonneg_scaled1074_error (f64OfNat 5) dec h5_props.1 hd_canon
    (f64ExpLe_mono (by omega) h5_props.2.2.2.1) (by decide : f64ExpLe 500 dec = true)
    h5_props.2.2.1 (by decide : f64IsNonNeg dec = true)
  have hprod_exp : f64ExpLe 300 prod = true :=
    f64ExpLe_mono (by omega) (f64Mul_expLe (f64OfNat 5) dec 52 (-55) h5_props.2.2.2.1 (by decide) (by omega) (by omega))
  have hload_props := f64Add_nonneg_props prod (f64OfNat 0) hprod_err.1 h0_props.1
    hprod_exp (f64ExpLe_mono (by omega) h0_props.2.2.2.1) hprod_err.2.2.1 h0_props.2.2.1
  have hpowK : ∀ K : Nat, ((2 ^ K : Nat) : Int) = (2 : Int) ^ K := fun K => by rw [Int.natCast_pow]; rfl
  have hpowN : ∀ a b : Nat, 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2
  have hPN_eq_split : ∀ k : Nat, k = 55 + 1019 → 2 ^ k = 2 ^ 55 * 2 ^ 1019 := fun k hk => by
    rw [hk]; exact hpowN 55 1019
  have hP_cast_eq : (2 : Int) ^ 1074 = ((2 ^ 1074 : Nat) : Int) := (hpowK 1074).symm
  have hdec_sc : ∀ k : Nat, k = (-55 + 1074 : Int).toNat →
      f64Scaled1074 dec = 7205759403792792 * ((2 ^ k : Nat) : Int) := by
    intro k hk
    have h2 : f64Scaled1074 dec = ((7205759403792792 * 2 ^ (-55 + 1074 : Int).toNat : Nat) : Int) := by
      unfold f64Scaled1074 dec; simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_mul, Int.natCast_pow]; rfl
    rw [h2, ← hk, Int.natCast_mul]; rfl
  have h1019 : (1019 : Nat) = (-55 + 1074 : Int).toNat := by decide
  have h5n : ((5 : Nat) : Int) = 5 := rfl
  have hprod_b := hprod_err.2.2.2
  rw [h5_props.2.2.2.2, h5n, hdec_sc 1019 h1019, Int.mul_assoc 5 ((2 : Int) ^ 1074) _, Int.mul_comm ((2 : Int) ^ 1074) _,
    ← Int.mul_assoc, ← Int.mul_assoc 5 7205759403792792] at hprod_b
  have hload_b := hload_props.2.2.2.2.2
  have h0n : ((0 : Nat) : Int) = 0 := rfl
  rw [h0_props.2.2.2.2, h0n, Int.zero_mul, Int.add_zero] at hload_b
  have hpow3 : ∀ K : Nat, 53 < 3 + K → two53 < 8 * 2 ^ K := fun K hK => by
    rw [two53_pow_eq, show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hK
  have hQ_gt := hpow3 1019 (by decide)
  have hload_lt : f64Scaled1074 load < (2 : Int) ^ 1074 :=
    boundary_witness_lt_one_aux (2 ^ 1019) (2 ^ 1074) (hPN_eq_split 1074 rfl) ((2 : Int) ^ 1074) hP_cast_eq hQ_gt
      (f64Scaled1074 prod) (f64Scaled1074 load) (f64Scaled1074_nonneg _ hprod_err.2.2.1) hprod_b hload_b
  have hnot_le : f64Le (f64OfInt 1) load = false := by
    by_cases ht : f64Le (f64OfInt 1) load = true
    · exfalso
      have h1n : ((1 : Nat) : Int) = 1 := rfl
      rw [h1_eq_ofNat, f64Le_iff_scaled1074 _ _ h1_props.1 hload_props.1 h1_props.2.1 hload_props.2.1,
        h1_props.2.2.2.2, h1n, Int.one_mul] at ht
      exact absurd hload_lt (Int.not_lt.mpr ht)
    · exact Bool.eq_false_iff.mpr ht
  refine ⟨?_, hex⟩
  unfold admitBucket
  dsimp only
  rw [hadv]
  have h_load : getBucketLoad { startedAt := 1000000000000, previousCount := 5, currentCount := 0 } 1048000000000 = load := by
    unfold getBucketLoad; dsimp only; rw [hsub, h0, h1, h2, hs, hd]
  rw [h_load, hnot_le]
  simp

private theorem getBucketLoad_decay_antimono (e1 e2 : Int)
    (he1 : e1.natAbs < 2 ^ 63) (he2 : e2.natAbs < 2 ^ 63) (hle : e1 ≤ e2) :
    f64Le (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt e2) f64OneBillion) f64WindowSeconds)) f64Zero f64One)
      (f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt e1) f64OneBillion) f64WindowSeconds)) f64Zero f64One) = true := by
  have hdp1 := getBucketLoad_decay_props e1 he1
  have hdp2 := getBucketLoad_decay_props e2 he2
  by_cases he1_le0 : e1 ≤ 0
  · have he0_np : f64Scaled1074 (f64OfInt e1) ≤ 0 := by
      by_cases hz : e1 = 0
      · rw [hz]; decide
      · have hlt : e1 < 0 := by omega
        have h0 : f64OfInt e1 = f64Neg (roundRatio false e1.natAbs 1 0) := by
          unfold f64OfInt
          have h1 : ¬(e1 == 0) := by intro h; simp at h; omega
          simp only [h1, Bool.false_eq_true, ↓reduceIte, hlt]
          exact roundRatio_neg _ 1 0
        have hra := roundRatio_scaled1074_error e1.natAbs 1 0 (by decide) (by have := natLog2_lt64 e1.natAbs he1; omega)
        have hnn := f64Scaled1074_nonneg _ hra.2.1
        rw [h0, f64Neg_scaled1074]; omega
    have he1_dp := f64Div_nonpos_left _ _ (f64OfInt_canonical _) (f64ExpLe_mono (by omega) (f64OfInt_expLe _ he1)) he0_np
      8388608000000000 (-23) f64OneBillion_eval (by decide) (by omega)
    have he2_dp := f64Div_nonpos_left _ _ (f64Div_canonical _ _)
      (by
        have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
          ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
        exact f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe _ he1) hb1 (by omega) (by omega)))
      he1_dp.2 8444249301319680 (-47) f64WindowSeconds_eval (by decide) (by omega)
    have hdv1 := f64Clamp_one_sub_nonpos _ hdp1.1 hdp1.2.1 he2_dp.2
    have hdv2 := f64Clamp_zero_one_scaled1074 _
      (f64Sub_canonical f64One _ f64One_canonical hdp2.1)
      (f64ExpLe_isFinite (f64Sub_expLe f64One _ 0 100 f64One_expLe hdp2.2.1 (by omega) (by omega)))
    rw [f64Le_iff_scaled1074 _ _ hdp2.2.2.1 hdp1.2.2.1 hdp2.2.2.2.1 hdp1.2.2.2.1, hdv1, hdv2]
    generalize (2 : Int) ^ 1074 = P
    omega
  · have he1_pos : 0 < e1 := by omega
    have he2_pos : 0 < e2 := by omega
    have hle_of := f64OfInt_mono_i64 e1 e2 he1 he2 hle
    have hnn1 := f64OfInt_nonneg_i64 e1 (by omega) he1
    have hnn2 := f64OfInt_nonneg_i64 e2 (by omega) he2
    have h1 := f64Div_nonneg_mono _ _ f64OneBillion (f64OfInt_canonical e1) (f64OfInt_canonical e2)
      (by rw [f64OneBillion_eval]; decide)
      (f64ExpLe_mono (by omega) (f64OfInt_expLe e1 he1))
      (f64ExpLe_mono (by omega) (f64OfInt_expLe e2 he2))
      hnn1 hnn2 8388608000000000 (-23) f64OneBillion_eval (by decide) (by omega) (by omega) hle_of
    have hb1 : ∃ nb sb eb, f64OneBillion = .finite nb sb eb ∧ two52 ≤ sb ∧ sb < two53 ∧ (-23 : Int) ≤ eb :=
      ⟨false, 8388608000000000, -23, f64OneBillion_eval, by decide, by decide, by omega⟩
    have hd1 := f64Div_nonneg_scaled1074_error (f64OfInt e1) f64OneBillion (f64OfInt_canonical e1)
      (f64ExpLe_mono (by omega) (f64OfInt_expLe e1 he1)) hnn1 8388608000000000 (-23) f64OneBillion_eval
      (by rw [f64OneBillion_eval]; decide) (by decide) (by omega) (by omega)
    have hd2 := f64Div_nonneg_scaled1074_error (f64OfInt e2) f64OneBillion (f64OfInt_canonical e2)
      (f64ExpLe_mono (by omega) (f64OfInt_expLe e2 he2)) hnn2 8388608000000000 (-23) f64OneBillion_eval
      (by rw [f64OneBillion_eval]; decide) (by decide) (by omega) (by omega)
    have h2 := f64Div_nonneg_mono _ _ f64WindowSeconds hd1.1 hd2.1
      (by rw [f64WindowSeconds_eval]; decide)
      (f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe e1 he1) hb1 (by omega) (by omega)))
      (f64ExpLe_mono (by omega) (f64Div_expLe _ _ 12 (-23) (f64OfInt_expLe e2 he2) hb1 (by omega) (by omega)))
      hd1.2.2.1 hd2.2.2.1 8444249301319680 (-47) f64WindowSeconds_eval (by decide) (by omega) (by omega) h1
    exact f64Clamp_one_sub_antimono _ _ hdp1.1 hdp2.1 hdp1.2.1 hdp2.2.1 h2

theorem getBucketLoad_mono_counts (b1 b2 : PermitBucket) (now : Int)
    (hs : b1.startedAt = b2.startedAt)
    (_hp1 : b1.previousCount < 2 ^ 32) (hp2 : b2.previousCount < 2 ^ 32)
    (_hc1 : b1.currentCount < 2 ^ 32) (hc2 : b2.currentCount < 2 ^ 32)
    (hle_p : b1.previousCount ≤ b2.previousCount) (hle_c : b1.currentCount ≤ b2.currentCount)
    (hel : (now - b1.startedAt).natAbs < 2 ^ 63) :
    f64Le (getBucketLoad b1 now) (getBucketLoad b2 now) = true := by
  have h253_32 : 2 ^ 32 < two53 := by decide
  have hp1_p := f64OfNat_of_lt53_props b1.previousCount (by omega)
  have hp2_p := f64OfNat_of_lt53_props b2.previousCount (by omega)
  have hc1_p := f64OfNat_of_lt53_props b1.currentCount (by omega)
  have hc2_p := f64OfNat_of_lt53_props b2.currentCount (by omega)
  have hdp := getBucketLoad_decay_props (now - b1.startedAt) hel
  let dv := f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now - b1.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One
  have hle_prev : f64Le (f64OfNat b1.previousCount) (f64OfNat b2.previousCount) = true :=
    (f64Le_iff_scaled1074 _ _ hp1_p.1 hp2_p.1 hp1_p.2.1 hp2_p.2.1).mpr (by
      rw [hp1_p.2.2.2.2, hp2_p.2.2.2.2]
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle_p) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2)))
  have hle_curr : f64Le (f64OfNat b1.currentCount) (f64OfNat b2.currentCount) = true :=
    (f64Le_iff_scaled1074 _ _ hc1_p.1 hc2_p.1 hc1_p.2.1 hc2_p.2.1).mpr (by
      rw [hc1_p.2.2.2.2, hc2_p.2.2.2.2]
      exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hle_c) (Int.pow_nonneg (by omega : (0 : Int) ≤ 2)))
  have hle_dv : f64Le dv dv = true :=
    (f64Le_iff_scaled1074 _ _ hdp.2.2.1 hdp.2.2.1 hdp.2.2.2.1 hdp.2.2.2.1).mpr (Int.le_refl _)
  have hmul_le := f64Mul_nonneg_mono (f64OfNat b1.previousCount) (f64OfNat b2.previousCount) dv dv
    hp1_p.1 hp2_p.1 hdp.2.2.1 hdp.2.2.1
    (f64ExpLe_mono (by omega) hp1_p.2.2.2.1) (f64ExpLe_mono (by omega) hp2_p.2.2.2.1)
    (f64ExpLe_mono (by omega) hdp.2.2.2.2.2) (f64ExpLe_mono (by omega) hdp.2.2.2.2.2)
    hp1_p.2.2.1 hp2_p.2.2.1 hdp.2.2.2.2.1 hdp.2.2.2.2.1 hle_prev hle_dv
  have hm1_e := f64Mul_expLe (f64OfNat b1.previousCount) dv 52 0 hp1_p.2.2.2.1 hdp.2.2.2.2.2 (by omega) (by omega)
  have hm2_e := f64Mul_expLe (f64OfNat b2.previousCount) dv 52 0 hp2_p.2.2.2.1 hdp.2.2.2.2.2 (by omega) (by omega)
  have hm1_f := f64Mul_nonneg_finite _ _ hp1_p.2.2.1 hdp.2.2.2.2.1 hp1_p.2.1 hdp.2.2.2.1
  have hm2_f := f64Mul_nonneg_finite _ _ hp2_p.2.2.1 hdp.2.2.2.2.1 hp2_p.2.1 hdp.2.2.2.1
  have hadd_le := f64Add_nonneg_mono _ _ (f64OfNat b1.currentCount) (f64OfNat b2.currentCount)
    (f64Mul_canonical _ _) (f64Mul_canonical _ _) hc1_p.1 hc2_p.1
    (f64ExpLe_mono (by omega) hm1_e) (f64ExpLe_mono (by omega) hm2_e)
    (f64ExpLe_mono (by omega) hc1_p.2.2.2.1) (f64ExpLe_mono (by omega) hc2_p.2.2.2.1)
    hm1_f hm2_f hc1_p.2.2.1 hc2_p.2.2.1 hmul_le hle_curr
  unfold getBucketLoad
  rw [← hs]
  exact hadd_le

private theorem advanceBucket_counts_lt (b : PermitBucket) (now : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32) :
    (advanceBucket b now).previousCount < 2 ^ 32 ∧ (advanceBucket b now).currentCount < 2 ^ 32 := by
  unfold advanceBucket; dsimp only
  split
  · dsimp only; omega
  · split
    · dsimp only; exact ⟨hc, by omega⟩
    · exact ⟨hp, hc⟩

theorem admitBucket_mono_counts (b1 b2 : PermitBucket) (now permits : Int)
    (hs : b1.startedAt = b2.startedAt)
    (hp1 : b1.previousCount < 2 ^ 32) (hp2 : b2.previousCount < 2 ^ 32)
    (hc1 : b1.currentCount < 2 ^ 32) (hc2 : b2.currentCount < 2 ^ 32)
    (hle_p : b1.previousCount ≤ b2.previousCount) (hle_c : b1.currentCount ≤ b2.currentCount)
    (hle : b1.startedAt ≤ now) (_hel : now - b1.startedAt < 2 ^ 63)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hadm : (admitBucket b2 now permits).2.admitted = true) :
    (admitBucket b1 now permits).2.admitted = true := by
  have hadv_hs : (advanceBucket b1 now).startedAt = (advanceBucket b2 now).startedAt := by
    unfold advanceBucket; dsimp only; rw [hs]
    split
    · rfl
    · split
      · rfl
      · exact hs
  have hadv_counts : (advanceBucket b1 now).previousCount ≤ (advanceBucket b2 now).previousCount ∧
      (advanceBucket b1 now).currentCount ≤ (advanceBucket b2 now).currentCount ∧
      (advanceBucket b1 now).previousCount < 2 ^ 32 ∧ (advanceBucket b2 now).previousCount < 2 ^ 32 ∧
      (advanceBucket b1 now).currentCount < 2 ^ 32 ∧ (advanceBucket b2 now).currentCount < 2 ^ 32 := by
    unfold advanceBucket; dsimp only; rw [hs]
    split
    · dsimp only; exact ⟨Nat.le_refl _, Nat.le_refl _, by decide, by decide, by decide, by decide⟩
    · split
      · dsimp only; exact ⟨hle_c, Nat.le_refl _, hc1, hc2, by decide, by decide⟩
      · exact ⟨hle_p, hle_c, hp1, hp2, hc1, hc2⟩
  have hadv_el : (now - (advanceBucket b1 now).startedAt).natAbs < 2 ^ 63 := by
    have ⟨_, h1⟩ := advanceBucket_elapsed_lt_window b1 now hle
    have : rateLimitWindowNs < 2 ^ 63 := by decide
    omega
  have hle_load := getBucketLoad_mono_counts (advanceBucket b1 now) (advanceBucket b2 now) now
    hadv_hs hadv_counts.2.2.1 hadv_counts.2.2.2.1 hadv_counts.2.2.2.2.1 hadv_counts.2.2.2.2.2
    hadv_counts.1 hadv_counts.2.1 hadv_el
  have hf1 := getBucketLoad_finite (advanceBucket b1 now) now hadv_counts.2.2.1 hadv_counts.2.2.2.2.1 hadv_el
  have hf2 := getBucketLoad_finite (advanceBucket b2 now) now hadv_counts.2.2.2.1 hadv_counts.2.2.2.2.2 (by rw [← hadv_hs]; exact hadv_el)
  have hc1' := getBucketLoad_canonical (advanceBucket b1 now) now
  have hc2' := getBucketLoad_canonical (advanceBucket b2 now) now
  have hperm_c := f64OfInt_canonical permits
  have hperm_f := f64ExpLe_isFinite (f64OfInt_expLe permits (by omega))
  unfold admitBucket at hadm ⊢
  dsimp only at hadm ⊢
  split at hadm
  · simp at hadm
  · next hnot2 =>
    have hsc_load := (f64Le_iff_scaled1074 _ _ hc1' hc2' hf1 hf2).mp hle_load
    have hnot1 : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b1 now) now) = false := by
      by_cases ht : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b1 now) now) = true
      · exfalso
        have hsc1 := (f64Le_iff_scaled1074 _ _ hperm_c hc1' hperm_f hf1).mp ht
        have hle2 := (f64Le_iff_scaled1074 _ _ hperm_c hc2' hperm_f hf2).mpr (Int.le_trans hsc1 hsc_load)
        exact absurd hle2 hnot2
      · cases h : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b1 now) now) <;> simp_all
    simp [hnot1]

theorem getBucketLoad_antimono_time (b : PermitBucket) (now1 now2 : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hle_time : now1 ≤ now2)
    (hel1 : (now1 - b.startedAt).natAbs < 2 ^ 63) (hel2 : (now2 - b.startedAt).natAbs < 2 ^ 63) :
    f64Le (getBucketLoad b now2) (getBucketLoad b now1) = true := by
  have h253_32 : 2 ^ 32 < two53 := by decide
  have hpp := f64OfNat_of_lt53_props b.previousCount (by omega)
  have hcp := f64OfNat_of_lt53_props b.currentCount (by omega)
  have hdp1 := getBucketLoad_decay_props (now1 - b.startedAt) hel1
  have hdp2 := getBucketLoad_decay_props (now2 - b.startedAt) hel2
  have hdv_anti := getBucketLoad_decay_antimono (now1 - b.startedAt) (now2 - b.startedAt) hel1 hel2 (by omega)
  have hle_prev : f64Le (f64OfNat b.previousCount) (f64OfNat b.previousCount) = true :=
    (f64Le_iff_scaled1074 _ _ hpp.1 hpp.1 hpp.2.1 hpp.2.1).mpr (Int.le_refl _)
  have hle_curr : f64Le (f64OfNat b.currentCount) (f64OfNat b.currentCount) = true :=
    (f64Le_iff_scaled1074 _ _ hcp.1 hcp.1 hcp.2.1 hcp.2.1).mpr (Int.le_refl _)
  have hmul_le := f64Mul_nonneg_mono (f64OfNat b.previousCount) (f64OfNat b.previousCount) _ _
    hpp.1 hpp.1 hdp2.2.2.1 hdp1.2.2.1
    (f64ExpLe_mono (by omega) hpp.2.2.2.1) (f64ExpLe_mono (by omega) hpp.2.2.2.1)
    (f64ExpLe_mono (by omega) hdp2.2.2.2.2.2) (f64ExpLe_mono (by omega) hdp1.2.2.2.2.2)
    hpp.2.2.1 hpp.2.2.1 hdp2.2.2.2.2.1 hdp1.2.2.2.2.1 hle_prev hdv_anti
  have hm2_e := f64Mul_expLe (f64OfNat b.previousCount) _ 52 0 hpp.2.2.2.1 hdp2.2.2.2.2.2 (by omega) (by omega)
  have hm1_e := f64Mul_expLe (f64OfNat b.previousCount) _ 52 0 hpp.2.2.2.1 hdp1.2.2.2.2.2 (by omega) (by omega)
  have hm2_f := f64Mul_nonneg_finite _ _ hpp.2.2.1 hdp2.2.2.2.2.1 hpp.2.1 hdp2.2.2.2.1
  have hm1_f := f64Mul_nonneg_finite _ _ hpp.2.2.1 hdp1.2.2.2.2.1 hpp.2.1 hdp1.2.2.2.1
  exact f64Add_nonneg_mono _ _ (f64OfNat b.currentCount) (f64OfNat b.currentCount)
    (f64Mul_canonical _ _) (f64Mul_canonical _ _) hcp.1 hcp.1
    (f64ExpLe_mono (by omega) hm2_e) (f64ExpLe_mono (by omega) hm1_e)
    (f64ExpLe_mono (by omega) hcp.2.2.2.1) (f64ExpLe_mono (by omega) hcp.2.2.2.1)
    hm2_f hm1_f hcp.2.2.1 hcp.2.2.1 hmul_le hle_curr

theorem admitBucket_mono_time (b : PermitBucket) (now1 now2 permits : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hle_s : b.startedAt ≤ now1) (hle_time : now1 ≤ now2) (hel2 : now2 - b.startedAt < 2 ^ 63)
    (hperm : 0 ≤ permits ∧ permits < 2 ^ 31)
    (hadm : (admitBucket b now1 permits).2.admitted = true) :
    (admitBucket b now2 permits).2.admitted = true := by
  have hb1_el : (now1 - (advanceBucket b now1).startedAt).natAbs < 2 ^ 63 := by
    have ⟨_, h1⟩ := advanceBucket_elapsed_lt_window b now1 hle_s
    have : rateLimitWindowNs < 2 ^ 63 := by decide
    omega
  have hb2_el : (now2 - (advanceBucket b now2).startedAt).natAbs < 2 ^ 63 := by
    have ⟨_, h1⟩ := advanceBucket_elapsed_lt_window b now2 (by omega)
    have : rateLimitWindowNs < 2 ^ 63 := by decide
    omega
  have ⟨hb1_p, hb1_c⟩ := advanceBucket_counts_lt b now1 hp hc
  have ⟨hb2_p, hb2_c⟩ := advanceBucket_counts_lt b now2 hp hc
  have hle_load : f64Le (getBucketLoad (advanceBucket b now2) now2) (getBucketLoad (advanceBucket b now1) now1) = true := by
    by_cases h2_two : now2 - b.startedAt ≥ rateLimitTwoWindowsNs
    · have hadv2 : advanceBucket b now2 = { startedAt := now2, previousCount := 0, currentCount := 0 } := by
        unfold advanceBucket; simp [h2_two]
      rw [hadv2, getBucketLoad_zero_counts]
      have hc1 := getBucketLoad_canonical (advanceBucket b now1) now1
      have hf1 := getBucketLoad_finite (advanceBucket b now1) now1 hb1_p hb1_c hb1_el
      have hnn1 := getBucketLoad_nonneg (advanceBucket b now1) now1 hb1_p hb1_c hb1_el
      rw [f64Le_iff_scaled1074 _ _ f64Zero_canonical hc1 rfl hf1]
      exact f64Scaled1074_nonneg _ hnn1
    · have h1_not2 : ¬(now1 - b.startedAt ≥ rateLimitTwoWindowsNs) := by omega
      by_cases h2_one : now2 - b.startedAt ≥ rateLimitWindowNs
      · have hadv2 : advanceBucket b now2 = { startedAt := b.startedAt + rateLimitWindowNs, previousCount := b.currentCount, currentCount := 0 } := by
          unfold advanceBucket; simp [h2_two, h2_one]
        by_cases h1_one : now1 - b.startedAt ≥ rateLimitWindowNs
        · have hadv1 : advanceBucket b now1 = { startedAt := b.startedAt + rateLimitWindowNs, previousCount := b.currentCount, currentCount := 0 } := by
            unfold advanceBucket; simp [h1_not2, h1_one]
          rw [hadv1, hadv2]
          exact getBucketLoad_antimono_time _ now1 now2 hc (by decide : (0 : Nat) < 2 ^ 32) hle_time (by rw [← hadv1]; exact hb1_el) (by rw [← hadv2]; exact hb2_el)
        · have hadv1 : advanceBucket b now1 = b := by unfold advanceBucket; simp [h1_not2, h1_one]
          have hc_le : f64Le (getBucketLoad (advanceBucket b now2) now2) (f64OfNat b.currentCount) = true := by
            rw [hadv2]
            have h0 := getBucketLoad_of_elapsed_le_zero { startedAt := b.startedAt + rateLimitWindowNs, previousCount := b.currentCount, currentCount := 0 }
              (b.startedAt + rateLimitWindowNs) hc (by dsimp only; decide) (by dsimp only; omega) (by dsimp only; rw [Int.sub_self]; decide)
            have hanti := getBucketLoad_antimono_time { startedAt := b.startedAt + rateLimitWindowNs, previousCount := b.currentCount, currentCount := 0 }
              (b.startedAt + rateLimitWindowNs) now2 hc (by dsimp only; decide) (by simp only [rateLimitWindowNs] at h2_one ⊢; omega)
              (by dsimp only; rw [Int.sub_self]; decide)
              (by rw [← hadv2]; exact hb2_el)
            rw [h0, Nat.add_zero] at hanti
            exact hanti
          have h1_ge_c : f64Le (f64OfNat b.currentCount) (getBucketLoad b now1) = true := by
            have h253_32 : 2 ^ 32 < two53 := by decide
            have hcp := f64OfNat_of_lt53_props b.currentCount (by omega)
            have hpp := f64OfNat_of_lt53_props b.previousCount (by omega)
            have hel1_b : (now1 - b.startedAt).natAbs < 2 ^ 63 := by rw [← hadv1]; exact hb1_el
            let dv1 := f64Clamp (f64Sub f64One (f64Div (f64Div (f64OfInt (now1 - b.startedAt)) f64OneBillion) f64WindowSeconds)) f64Zero f64One
            have hdp1 := getBucketLoad_decay_props (now1 - b.startedAt) hel1_b
            have hm_nn := f64Mul_nonneg_finite _ _ hpp.2.2.1 hdp1.2.2.2.2.1 hpp.2.1 hdp1.2.2.2.1
            have hm_e := f64Mul_expLe (f64OfNat b.previousCount) dv1 52 0 hpp.2.2.2.1 hdp1.2.2.2.2.2 (by omega) (by omega)
            have hm_ge0 : f64Le f64Zero (f64Mul (f64OfNat b.previousCount) dv1) = true := by
              rw [f64Le_iff_scaled1074 _ _ f64Zero_canonical (f64Mul_canonical _ _) rfl (f64ExpLe_isFinite hm_e)]
              exact f64Scaled1074_nonneg _ hm_nn
            have hcurr_le : f64Le (f64OfNat b.currentCount) (f64OfNat b.currentCount) = true :=
              (f64Le_iff_scaled1074 _ _ hcp.1 hcp.1 hcp.2.1 hcp.2.1).mpr (Int.le_refl _)
            have hzero_curr := f64Add_nonneg_mono f64Zero (f64Mul (f64OfNat b.previousCount) dv1) (f64OfNat b.currentCount) (f64OfNat b.currentCount)
              f64Zero_canonical (f64Mul_canonical _ _) hcp.1 hcp.1
              (by decide) (f64ExpLe_mono (by omega) hm_e) (f64ExpLe_mono (by omega) hcp.2.2.2.1) (f64ExpLe_mono (by omega) hcp.2.2.2.1)
              (by decide) hm_nn hcp.2.2.1 hcp.2.2.1 hm_ge0 hcurr_le
            have hadd_z : f64Add f64Zero (f64OfNat b.currentCount) = f64OfNat b.currentCount := by
              by_cases hc0 : b.currentCount = 0
              · rw [hc0]; decide
              · obtain ⟨sig, exp, heqc, _⟩ := f64OfNat_normal b.currentCount (by omega) hc
                rw [heqc]; rfl
            rw [hadd_z] at hzero_curr
            exact hzero_curr
          have h253_32 : 2 ^ 32 < two53 := by decide
          have hcp := f64OfNat_of_lt53_props b.currentCount (by omega)
          have hf1 := getBucketLoad_finite (advanceBucket b now1) now1 hb1_p hb1_c hb1_el
          have hf2 := getBucketLoad_finite (advanceBucket b now2) now2 hb2_p hb2_c hb2_el
          have hsc2 := (f64Le_iff_scaled1074 _ _ (getBucketLoad_canonical _ _) hcp.1 hf2 hcp.2.1).mp hc_le
          have hsc1 := (f64Le_iff_scaled1074 _ _ hcp.1 (getBucketLoad_canonical b now1) hcp.2.1 (by rw [← hadv1]; exact hf1)).mp h1_ge_c
          rw [hadv1, f64Le_iff_scaled1074 _ _ (getBucketLoad_canonical _ _) (by rw [← hadv1]; exact getBucketLoad_canonical _ _) hf2 (by rw [← hadv1]; exact hf1)]
          exact Int.le_trans hsc2 hsc1
      · have h1_not1 : ¬(now1 - b.startedAt ≥ rateLimitWindowNs) := by omega
        have hadv1 : advanceBucket b now1 = b := by unfold advanceBucket; simp [h1_not2, h1_not1]
        have hadv2 : advanceBucket b now2 = b := by unfold advanceBucket; simp [h2_two, h2_one]
        rw [hadv1, hadv2]
        have hel1' : (now1 - b.startedAt).natAbs < 2 ^ 63 := by rw [← hadv1]; exact hb1_el
        have hel2' : (now2 - b.startedAt).natAbs < 2 ^ 63 := by rw [← hadv2]; exact hb2_el
        exact getBucketLoad_antimono_time b now1 now2 hp hc hle_time hel1' hel2'
  have hf1 := getBucketLoad_finite (advanceBucket b now1) now1 hb1_p hb1_c hb1_el
  have hf2 := getBucketLoad_finite (advanceBucket b now2) now2 hb2_p hb2_c hb2_el
  have hperm_c := f64OfInt_canonical permits
  have hperm_f := f64ExpLe_isFinite (f64OfInt_expLe permits (by omega))
  unfold admitBucket at hadm ⊢
  dsimp only at hadm ⊢
  split at hadm
  · simp at hadm
  · next hnot1 =>
    have hsc_load := (f64Le_iff_scaled1074 _ _ (getBucketLoad_canonical _ _) (getBucketLoad_canonical _ _) hf2 hf1).mp hle_load
    have hnot2 : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b now2) now2) = false := by
      by_cases ht : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b now2) now2) = true
      · exfalso
        have hsc2 := (f64Le_iff_scaled1074 _ _ hperm_c (getBucketLoad_canonical _ _) hperm_f hf2).mp ht
        have hle1 := (f64Le_iff_scaled1074 _ _ hperm_c (getBucketLoad_canonical _ _) hperm_f hf1).mpr (Int.le_trans hsc2 hsc_load)
        exact absurd hle1 hnot1
      · cases h : f64Le (f64OfInt permits) (getBucketLoad (advanceBucket b now2) now2) <;> simp_all
    simp [hnot2]

theorem admitBucket_mono_permits (b : PermitBucket) (now permits1 permits2 : Int)
    (hp : b.previousCount < 2 ^ 32) (hc : b.currentCount < 2 ^ 32)
    (hle : b.startedAt ≤ now) (_hel : now - b.startedAt < 2 ^ 63)
    (hp1 : permits1.natAbs < 2 ^ 63) (hp2 : permits2.natAbs < 2 ^ 63)
    (hle_p : permits1 ≤ permits2)
    (hadm : (admitBucket b now permits1).2.admitted = true) :
    (admitBucket b now permits2).2.admitted = true := by
  have hadv_el : (now - (advanceBucket b now).startedAt).natAbs < 2 ^ 63 := by
    have ⟨_, h1⟩ := advanceBucket_elapsed_lt_window b now hle
    have : rateLimitWindowNs < 2 ^ 63 := by decide
    omega
  have ⟨hadv_p, hadv_c⟩ := advanceBucket_counts_lt b now hp hc
  have hf := getBucketLoad_finite (advanceBucket b now) now hadv_p hadv_c hadv_el
  have hcl := getBucketLoad_canonical (advanceBucket b now) now
  have hle_perm := f64OfInt_mono_i64 permits1 permits2 hp1 hp2 hle_p
  have hsc_p := (f64Le_iff_scaled1074 _ _ (f64OfInt_canonical permits1) (f64OfInt_canonical permits2)
    (f64ExpLe_isFinite (f64OfInt_expLe permits1 hp1)) (f64ExpLe_isFinite (f64OfInt_expLe permits2 hp2))).mp hle_perm
  unfold admitBucket at hadm ⊢
  dsimp only at hadm ⊢
  split at hadm
  · simp at hadm
  · next hnot1 =>
    have hnot2 : f64Le (f64OfInt permits2) (getBucketLoad (advanceBucket b now) now) = false := by
      by_cases ht : f64Le (f64OfInt permits2) (getBucketLoad (advanceBucket b now) now) = true
      · exfalso
        have hsc2 := (f64Le_iff_scaled1074 _ _ (f64OfInt_canonical permits2) hcl
          (f64ExpLe_isFinite (f64OfInt_expLe permits2 hp2)) hf).mp ht
        have hle1 := (f64Le_iff_scaled1074 _ _ (f64OfInt_canonical permits1) hcl
          (f64ExpLe_isFinite (f64OfInt_expLe permits1 hp1)) hf).mpr (Int.le_trans hsc_p hsc2)
        exact absurd hle1 hnot1
      · cases h : f64Le (f64OfInt permits2) (getBucketLoad (advanceBucket b now) now) <;> simp_all
    simp [hnot2]

-- ============================================================================
-- 4. Bucket-Table Ceiling, Stale Eviction, and IPv6 /64 Key Masking
-- ============================================================================

inductive AddressKind where
  | empty
  | ipv4
  | ipv6
  deriving DecidableEq, Repr

structure AddressKey where
  kind : AddressKind
  bytes : List UInt8
  deriving DecidableEq, Repr

def buildBucketKey (k : AddressKey) : AddressKey :=
  match k.kind with
  | .ipv6 => { kind := .ipv6, bytes := k.bytes.take 8 ++ List.replicate 8 0 }
  | .ipv4 => { kind := .ipv4, bytes := k.bytes.take 4 ++ List.replicate 12 0 }
  | .empty => { kind := .empty, bytes := List.replicate 16 0 }

theorem buildBucketKey_preserves_kind (k : AddressKey) :
    (buildBucketKey k).kind = k.kind := by
  unfold buildBucketKey
  cases k.kind <;> rfl

theorem buildBucketKey_idempotent (k : AddressKey) (hlen : k.bytes.length = 16) :
    buildBucketKey (buildBucketKey k) = buildBucketKey k := by
  cases hk : k.kind with
  | empty => simp [buildBucketKey, hk]
  | ipv4 =>
    simp only [buildBucketKey, hk]
    have h4 : (k.bytes.take 4).length = 4 := by simp [List.length_take, hlen]
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]
  | ipv6 =>
    simp only [buildBucketKey, hk]
    have h8 : (k.bytes.take 8).length = 8 := by simp [List.length_take, hlen]
    rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

theorem buildBucketKey_ipv6_clears_host_id (k : AddressKey)
    (hk : k.kind = .ipv6) (hlen : k.bytes.length = 16) :
    (buildBucketKey k).bytes.drop 8 = List.replicate 8 0 := by
  simp only [buildBucketKey, hk, List.drop_append]
  have h8 : (k.bytes.take 8).length = 8 := by simp [List.length_take, hlen]
  rw [h8, Nat.sub_self, List.drop_zero, List.drop_of_length_le (by omega), List.nil_append]

theorem buildBucketKey_ipv6_prefix_collision (k1 k2 : AddressKey)
    (hk1 : k1.kind = .ipv6) (hk2 : k2.kind = .ipv6)
    (hpfx : k1.bytes.take 8 = k2.bytes.take 8) :
    buildBucketKey k1 = buildBucketKey k2 := by
  simp only [buildBucketKey, hk1, hk2, hpfx]

structure PermitTable where
  permitsPerMinute : Int
  maxBuckets : Nat
  entries : List (AddressKey × PermitBucket)
  deriving DecidableEq, Repr

def lookupBucket (entries : List (AddressKey × PermitBucket)) (k : AddressKey) : Option PermitBucket :=
  match entries with
  | [] => none
  | (k0, b0) :: rest => if k0 == k then some b0 else lookupBucket rest k

def upsertBucket (entries : List (AddressKey × PermitBucket)) (k : AddressKey) (b : PermitBucket) :
    List (AddressKey × PermitBucket) :=
  match entries with
  | [] => [(k, b)]
  | (k0, b0) :: rest => if k0 == k then (k0, b) :: rest else (k0, b0) :: upsertBucket rest k b

def bucketIsStale (b : PermitBucket) (now : Int) : Bool :=
  decide (now - b.startedAt ≥ rateLimitTwoWindowsNs)

def evictStaleBuckets (t : PermitTable) (now : Int) : PermitTable :=
  { t with entries := t.entries.filter (fun p => !bucketIsStale p.2 now) }

def admitTable (t : PermitTable) (callerKey : AddressKey) (now : Int) : PermitTable × PermitDecision :=
  let bucketKey := buildBucketKey callerKey
  let t1 := if t.entries.length ≥ t.maxBuckets then evictStaleBuckets t now else t
  match lookupBucket t1.entries bucketKey with
  | some b =>
    let (b', dec) := admitBucket b now t1.permitsPerMinute
    ({ t1 with entries := upsertBucket t1.entries bucketKey b' }, dec)
  | none =>
    if t1.entries.length ≥ t1.maxBuckets then
      (t1, { admitted := false, retryAfterSeconds := rateLimitCeilingRetryAfter })
    else
      let fresh : PermitBucket := { startedAt := now, previousCount := 0, currentCount := 0 }
      let (b', dec) := admitBucket fresh now t1.permitsPerMinute
      ({ t1 with entries := t1.entries ++ [(bucketKey, b')] }, dec)

def noDupKeys {α β : Type} [DecidableEq α] : List (α × β) → Prop
  | [] => True
  | (k, _) :: rest => (∀ p ∈ rest, p.1 ≠ k) ∧ noDupKeys rest

-- Theorems for evictStaleBuckets
theorem evictStaleBuckets_sound (t : PermitTable) (now : Int) (k : AddressKey) (b : PermitBucket)
    (hmem : (k, b) ∈ (evictStaleBuckets t now).entries) :
    now - b.startedAt < rateLimitTwoWindowsNs := by
  unfold evictStaleBuckets at hmem
  rw [List.mem_filter] at hmem
  have hnot : bucketIsStale b now = false := by
    have := hmem.2; simp at this; exact this
  unfold bucketIsStale at hnot
  simp only [decide_eq_false_iff_not] at hnot
  omega

theorem evictStaleBuckets_complete (t : PermitTable) (now : Int) (k : AddressKey) (b : PermitBucket)
    (hmem : (k, b) ∈ t.entries) (hlive : now - b.startedAt < rateLimitTwoWindowsNs) :
    (k, b) ∈ (evictStaleBuckets t now).entries := by
  unfold evictStaleBuckets
  rw [List.mem_filter]
  refine ⟨hmem, ?_⟩
  unfold bucketIsStale
  simp [decide_eq_false (by omega : ¬ (now - b.startedAt ≥ rateLimitTwoWindowsNs))]

theorem evictStaleBuckets_len_le (t : PermitTable) (now : Int) :
    (evictStaleBuckets t now).entries.length ≤ t.entries.length := by
  unfold evictStaleBuckets
  exact List.length_filter_le _ _

theorem evictStaleBuckets_idempotent (t : PermitTable) (now : Int) :
    evictStaleBuckets (evictStaleBuckets t now) now = evictStaleBuckets t now := by
  unfold evictStaleBuckets
  dsimp only
  congr 1
  induction t.entries with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    split
    · next h => simp [h, ih]
    · exact ih

theorem noDupKeys_filter {α β : Type} [DecidableEq α] (xs : List (α × β)) (p : α × β → Bool)
    (hnd : noDupKeys xs) : noDupKeys (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons hd tl ih =>
    rcases hnd with ⟨hnot, htl⟩
    simp only [List.filter_cons]
    split
    · refine ⟨?_, ih htl⟩
      intro q hq
      rw [List.mem_filter] at hq
      exact hnot q hq.1
    · exact ih htl

theorem evictStaleBuckets_preserves_noDup (t : PermitTable) (now : Int)
    (hnd : noDupKeys t.entries) : noDupKeys (evictStaleBuckets t now).entries :=
  noDupKeys_filter t.entries _ hnd

theorem evictStaleBuckets_noop (t : PermitTable) (now : Int)
    (hlive : ∀ p ∈ t.entries, now - p.2.startedAt < rateLimitTwoWindowsNs) :
    evictStaleBuckets t now = t := by
  unfold evictStaleBuckets
  cases t with
  | mk ppm mb entries =>
    congr 1
    induction entries with
    | nil => rfl
    | cons p rest ih =>
      have hp := hlive p (by simp)
      have hrest : ∀ q ∈ rest, now - q.2.startedAt < rateLimitTwoWindowsNs :=
        fun q hq => hlive q (by simp [hq])
      have hnot : bucketIsStale p.2 now = false := by
        unfold bucketIsStale
        simp [decide_eq_false (by omega : ¬ (now - p.2.startedAt ≥ rateLimitTwoWindowsNs))]
      simp [hnot, ih hrest]

-- Helper lemmas for lookupBucket / upsertBucket
theorem upsertBucket_length {entries : List (AddressKey × PermitBucket)} {k : AddressKey} {b : PermitBucket}
    (hfound : (lookupBucket entries k).isSome = true) :
    (upsertBucket entries k b).length = entries.length := by
  induction entries with
  | nil => simp [lookupBucket] at hfound
  | cons hd tl ih =>
    rcases hd with ⟨k0, b0⟩
    simp only [lookupBucket, upsertBucket] at hfound ⊢
    by_cases heq : k0 == k
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hfound ⊢
      rw [ih hfound]

theorem lookupBucket_none_not_mem (entries : List (AddressKey × PermitBucket)) (k : AddressKey)
    (hnone : lookupBucket entries k = none) : ∀ b, (k, b) ∉ entries := by
  induction entries with
  | nil => intro b h; cases h
  | cons hd tl ih =>
    rcases hd with ⟨k0, b0⟩
    simp only [lookupBucket] at hnone
    by_cases heq : k0 == k
    · simp [heq] at hnone
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hnone
      intro b hmem
      cases hmem with
      | head =>
        have : (k == k) = true := by simp
        simp_all
      | tail _ htl => exact ih hnone b htl

-- Theorems for admitTable
theorem admitTable_ceiling_invariant (t : PermitTable) (callerKey : AddressKey) (now : Int)
    (hle : t.entries.length ≤ t.maxBuckets) (_hpos : 0 < t.maxBuckets) :
    (admitTable t callerKey now).1.entries.length ≤ t.maxBuckets := by
  unfold admitTable
  dsimp only
  have hstep : ∀ (t1 : PermitTable), t1.entries.length ≤ t1.maxBuckets → t1.maxBuckets = t.maxBuckets →
      (match lookupBucket t1.entries (buildBucketKey callerKey) with
      | some b =>
        (({ permitsPerMinute := t1.permitsPerMinute, maxBuckets := t1.maxBuckets,
            entries := upsertBucket t1.entries (buildBucketKey callerKey) (admitBucket b now t1.permitsPerMinute).1 } : PermitTable),
         (admitBucket b now t1.permitsPerMinute).2)
      | none =>
        if t1.entries.length ≥ t1.maxBuckets then
          (t1, { admitted := false, retryAfterSeconds := rateLimitCeilingRetryAfter })
        else
          (({ permitsPerMinute := t1.permitsPerMinute, maxBuckets := t1.maxBuckets,
              entries := t1.entries ++ [(buildBucketKey callerKey, (admitBucket { startedAt := now, previousCount := 0, currentCount := 0 } now t1.permitsPerMinute).1)] } : PermitTable),
           (admitBucket { startedAt := now, previousCount := 0, currentCount := 0 } now t1.permitsPerMinute).2)).1.entries.length ≤ t.maxBuckets := by
    intro t1 ht1 hm
    split
    · next b hlu =>
      dsimp only
      rw [upsertBucket_length (by rw [hlu]; rfl), ← hm]
      exact ht1
    · next hlu =>
      split
      · rw [← hm]; exact ht1
      · simp only [List.length_append, List.length_singleton]; omega
  by_cases hfull : t.entries.length ≥ t.maxBuckets
  · simp only [hfull, ↓reduceIte]
    exact hstep (evictStaleBuckets t now) (Nat.le_trans (evictStaleBuckets_len_le t now) hle) rfl
  · simp only [hfull, ↓reduceIte]
    simpa [hfull] using hstep t hle rfl

theorem admitTable_full_live_refuses_newcomer (t : PermitTable) (callerKey : AddressKey) (now : Int)
    (hfull : t.entries.length ≥ t.maxBuckets)
    (hlive : ∀ p ∈ t.entries, now - p.2.startedAt < rateLimitTwoWindowsNs)
    (hnew : lookupBucket t.entries (buildBucketKey callerKey) = none) :
    admitTable t callerKey now = (t, { admitted := false, retryAfterSeconds := rateLimitCeilingRetryAfter }) := by
  have hevict := evictStaleBuckets_noop t now hlive
  unfold admitTable
  dsimp only
  simp only [hfull, ↓reduceIte, hevict, hnew]

theorem admitTable_full_live_preserves_existing (t : PermitTable) (callerKey : AddressKey) (now : Int)
    (b : PermitBucket)
    (hfound : lookupBucket t.entries (buildBucketKey callerKey) = some b)
    (hlive : ∀ p ∈ t.entries, now - p.2.startedAt < rateLimitTwoWindowsNs)
    (hadmit : (admitBucket b now t.permitsPerMinute).2.admitted = true) :
    (admitTable t callerKey now).2.admitted = true := by
  have hevict := evictStaleBuckets_noop t now hlive
  unfold admitTable
  dsimp only
  have ht1 : (if t.entries.length ≥ t.maxBuckets then evictStaleBuckets t now else t) = t := by
    split
    · exact hevict
    · rfl
  rw [ht1, hfound]
  exact hadmit

theorem admitTable_stale_eviction_unblocks_newcomer (t : PermitTable) (callerKey : AddressKey) (now : Int)
    (hfull : t.entries.length = t.maxBuckets) (_hpos : 0 < t.maxBuckets)
    (hstale : ∃ p ∈ t.entries, now - p.2.startedAt ≥ rateLimitTwoWindowsNs)
    (hnew : lookupBucket t.entries (buildBucketKey callerKey) = none)
    (hpermLo : 1 ≤ t.permitsPerMinute) (hpermHi : t.permitsPerMinute < 2 ^ 32) :
    (admitTable t callerKey now).2.admitted = true := by
  rcases hstale with ⟨ps, hps_mem, hps_stale⟩
  have hfilt_lt : ∀ (xs : List (AddressKey × PermitBucket)),
      ps ∈ xs → (xs.filter (fun p => !bucketIsStale p.2 now)).length < xs.length := by
    intro xs hmem
    induction xs with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hmem with
      | head =>
        have hst : bucketIsStale ps.2 now = true := by
          unfold bucketIsStale; simp [hps_stale]
        simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have := List.length_filter_le (fun p : AddressKey × PermitBucket => !bucketIsStale p.2 now) tl
        omega
      | tail _ htl =>
        have ih1 := ih htl
        split <;> (try simp only [List.length_cons]) <;> omega
  have hlt_len : (evictStaleBuckets t now).entries.length < t.entries.length := by
    unfold evictStaleBuckets
    exact hfilt_lt t.entries hps_mem
  have hlu_none : lookupBucket (evictStaleBuckets t now).entries (buildBucketKey callerKey) = none := by
    by_cases hsome : (lookupBucket (evictStaleBuckets t now).entries (buildBucketKey callerKey)).isSome = true
    · exfalso
      have hmem_filt : ∀ (xs : List (AddressKey × PermitBucket)) (k : AddressKey),
          (lookupBucket xs k).isSome = true → ∃ b, (k, b) ∈ xs := by
        intro xs k h
        induction xs with
        | nil => simp [lookupBucket] at h
        | cons hd tl ih =>
          rcases hd with ⟨k0, b0⟩
          simp only [lookupBucket] at h
          by_cases heq : k0 == k
          · have : k0 = k := by simpa using heq
            subst this; exact ⟨b0, by simp⟩
          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨b1, hb1⟩ := ih h
            exact ⟨b1, List.mem_cons_of_mem _ hb1⟩
      obtain ⟨b1, hb1⟩ := hmem_filt _ _ hsome
      unfold evictStaleBuckets at hb1
      rw [List.mem_filter] at hb1
      exact lookupBucket_none_not_mem t.entries _ hnew b1 hb1.1
    · cases hlu : lookupBucket (evictStaleBuckets t now).entries (buildBucketKey callerKey) with
      | none => rfl
      | some v => simp [hlu] at hsome
  unfold admitTable
  dsimp only
  have hge : t.entries.length ≥ t.maxBuckets := by omega
  simp only [hge, ↓reduceIte, hlu_none]
  have hm : (evictStaleBuckets t now).maxBuckets = t.maxBuckets := rfl
  have hnot_full : ¬ ((evictStaleBuckets t now).entries.length ≥ t.maxBuckets) := by omega
  simp only [hm, hnot_full, ↓reduceIte]
  have hadm := (admitBucket_fresh_admits now t.permitsPerMinute hpermLo hpermHi).1
  have hppm : (evictStaleBuckets t now).permitsPerMinute = t.permitsPerMinute := rfl
  rw [hppm, hadm]

-- ============================================================================
-- 5. Login Throttle Email Key, Address Parsing, and Pair Key
-- ============================================================================

def isTrimByte (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 9 || b == 13 || b == 12 || b == 11

def isSpaceTab (b : UInt8) : Bool :=
  b == 32 || b == 9

def trimLeftWith (p : UInt8 → Bool) : List UInt8 → List UInt8
  | [] => []
  | b :: bs => if p b then trimLeftWith p bs else b :: bs

def trimBytes (bs : List UInt8) : List UInt8 :=
  (trimLeftWith isTrimByte (trimLeftWith isTrimByte bs).reverse).reverse

def asciiLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

def asciiToLowerBytes (bs : List UInt8) : List UInt8 :=
  bs.map asciiLowerByte

def buildEmailKey (email : List UInt8) : List UInt8 :=
  asciiToLowerBytes ((trimBytes email).take loginThrottleMaximumEmailByteCount)

def EmailKeySpec (email key : List UInt8) : Prop :=
  key.length ≤ loginThrottleMaximumEmailByteCount ∧
  (∀ b ∈ key, ¬(65 ≤ b.toNat ∧ b.toNat ≤ 90)) ∧
  key = asciiToLowerBytes ((trimBytes email).take loginThrottleMaximumEmailByteCount)

theorem buildEmailKey_length_le_320 (email : List UInt8) :
    (buildEmailKey email).length ≤ loginThrottleMaximumEmailByteCount := by
  unfold buildEmailKey asciiToLowerBytes
  rw [List.length_map, List.length_take]
  exact Nat.min_le_left _ _

theorem asciiLowerByte_no_upper (b : UInt8) :
    ¬(65 ≤ (asciiLowerByte b).toNat ∧ (asciiLowerByte b).toNat ≤ 90) := by
  unfold asciiLowerByte
  split
  · next h =>
    have hlt : b.toNat + 32 < 256 := by omega
    have hmod : (UInt8.ofNat (b.toNat + 32)).toNat = b.toNat + 32 := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    omega
  · next h => exact h

theorem buildEmailKey_no_uppercase (email : List UInt8) :
    ∀ b ∈ buildEmailKey email, ¬(65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
  unfold buildEmailKey asciiToLowerBytes
  intro b hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨a, _, rfl⟩
  exact asciiLowerByte_no_upper a

theorem trimLeftWith_idempotent (p : UInt8 → Bool) (bs : List UInt8) :
    trimLeftWith p (trimLeftWith p bs) = trimLeftWith p bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [trimLeftWith]
    split
    · exact ih
    · next h => simp [trimLeftWith, h]

theorem trimLeftWith_cons_trim {p : UInt8 → Bool} {c : UInt8} (hc : p c = true) (bs : List UInt8) :
    trimLeftWith p (c :: bs) = trimLeftWith p bs := by
  simp [trimLeftWith, hc]

theorem trimBytes_trim_prefix {c : UInt8} (hc : isTrimByte c = true) (bs : List UInt8) :
    trimBytes (c :: bs) = trimBytes bs := by
  unfold trimBytes
  rw [trimLeftWith_cons_trim hc]

theorem trimBytes_trim_suffix {c : UInt8} (hc : isTrimByte c = true) (bs : List UInt8) :
    trimBytes (bs ++ [c]) = trimBytes bs := by
  unfold trimBytes
  have h1 : trimLeftWith isTrimByte (bs ++ [c]) = trimLeftWith isTrimByte bs ++ [c] ∨
      trimLeftWith isTrimByte (bs ++ [c]) = [] := by
    induction bs with
    | nil => simp [trimLeftWith, hc]
    | cons b rest ih =>
      simp only [List.cons_append, trimLeftWith]
      split
      · exact ih
      · left; rfl
  rcases h1 with h1 | h1
  · rw [h1, List.reverse_append, List.reverse_singleton, List.singleton_append, trimLeftWith_cons_trim hc]
  · rw [h1]
    have h2 : trimLeftWith isTrimByte bs = [] := by
      induction bs with
      | nil => rfl
      | cons b rest ih =>
        simp only [List.cons_append, trimLeftWith] at h1 ⊢
        split at h1
        · next hb => simp [hb]; exact ih h1
        · simp at h1
    rw [h2]

theorem buildEmailKey_trim_prefix {c : UInt8} (hc : isTrimByte c = true) (email : List UInt8) :
    buildEmailKey (c :: email) = buildEmailKey email := by
  unfold buildEmailKey
  rw [trimBytes_trim_prefix hc]

theorem buildEmailKey_trim_suffix {c : UInt8} (hc : isTrimByte c = true) (email : List UInt8) :
    buildEmailKey (email ++ [c]) = buildEmailKey email := by
  unfold buildEmailKey
  rw [trimBytes_trim_suffix hc]

theorem isTrimByte_ofNat_lt_33 (n : Nat) (h1 : 65 ≤ n) (h2 : n ≤ 122) :
    isTrimByte (UInt8.ofNat n) = false := by
  unfold isTrimByte
  have hmod : (UInt8.ofNat n).toNat = n := by
    simp [Nat.mod_eq_of_lt (by omega : n < 256)]
  have h32 : (32 : UInt8).toNat = 32 := by decide
  have h10 : (10 : UInt8).toNat = 10 := by decide
  have h9 : (9 : UInt8).toNat = 9 := by decide
  have h13 : (13 : UInt8).toNat = 13 := by decide
  have h12 : (12 : UInt8).toNat = 12 := by decide
  have h11 : (11 : UInt8).toNat = 11 := by decide
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> intro heq <;>
    (have ht := congrArg UInt8.toNat heq; rw [hmod] at ht; omega)

theorem isTrimByte_asciiLower (b : UInt8) :
    isTrimByte (asciiLowerByte b) = isTrimByte b := by
  unfold asciiLowerByte
  split
  · next h =>
    have h1 : isTrimByte b = false := by
      have : b = UInt8.ofNat b.toNat := by simp
      rw [this]
      exact isTrimByte_ofNat_lt_33 b.toNat h.1 (by omega)
    have h2 : isTrimByte (UInt8.ofNat (b.toNat + 32)) = false :=
      isTrimByte_ofNat_lt_33 (b.toNat + 32) (by omega) (by omega)
    rw [h1, h2]
  · rfl

theorem trimLeftWith_map_lower (bs : List UInt8) :
    trimLeftWith isTrimByte (asciiToLowerBytes bs) = asciiToLowerBytes (trimLeftWith isTrimByte bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [asciiToLowerBytes, List.map_cons, trimLeftWith, isTrimByte_asciiLower]
    split
    · exact ih
    · rfl

theorem trimBytes_map_lower (bs : List UInt8) :
    trimBytes (asciiToLowerBytes bs) = asciiToLowerBytes (trimBytes bs) := by
  unfold trimBytes
  rw [trimLeftWith_map_lower]
  have hrev : (asciiToLowerBytes (trimLeftWith isTrimByte bs)).reverse =
      asciiToLowerBytes (trimLeftWith isTrimByte bs).reverse := by
    simp [asciiToLowerBytes, List.map_reverse]
  rw [hrev, trimLeftWith_map_lower]
  simp only [asciiToLowerBytes, List.map_reverse]

theorem asciiLowerByte_idempotent (b : UInt8) :
    asciiLowerByte (asciiLowerByte b) = asciiLowerByte b := by
  by_cases h : 65 ≤ b.toNat ∧ b.toNat ≤ 90
  · have hstep : asciiLowerByte b = UInt8.ofNat (b.toNat + 32) := by
      unfold asciiLowerByte; simp [h]
    rw [hstep]
    have h1 : (UInt8.ofNat (b.toNat + 32)).toNat = b.toNat + 32 := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b.toNat + 32 < 256)]
    unfold asciiLowerByte
    split
    · next hbad => rw [h1] at hbad; exfalso; omega
    · rfl
  · unfold asciiLowerByte; simp [h]

theorem buildEmailKey_lower_commutes (email : List UInt8) :
    buildEmailKey (asciiToLowerBytes email) = buildEmailKey email := by
  unfold buildEmailKey
  rw [trimBytes_map_lower]
  simp only [asciiToLowerBytes, List.map_take, List.map_map]
  congr 2
  funext b
  exact asciiLowerByte_idempotent b

theorem trimLeftWith_no_leading (p : UInt8 → Bool) (bs : List UInt8) :
    match trimLeftWith p bs with
    | [] => True
    | b :: _ => p b = false := by
  induction bs with
  | nil => trivial
  | cons b rest ih =>
    simp only [trimLeftWith]
    by_cases hp : p b = true
    · simp only [hp, ↓reduceIte]; exact ih
    · simp [hp]

theorem trimLeftWith_append_nonTrim {p : UInt8 → Bool} {c : UInt8} (hc : p c = false) (zs : List UInt8) :
    ∃ us, trimLeftWith p (zs ++ [c]) = us ++ [c] := by
  induction zs with
  | nil => exact ⟨[], by simp [trimLeftWith, hc]⟩
  | cons z zs ih =>
    simp only [List.cons_append, trimLeftWith]
    by_cases hz : p z = true
    · simp only [hz, ↓reduceIte]; exact ih
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      exact ⟨z :: zs, rfl⟩

theorem trimBytes_idempotent (bs : List UInt8) :
    trimBytes (trimBytes bs) = trimBytes bs := by
  unfold trimBytes
  have hno_left : ∀ c rest, trimLeftWith isTrimByte bs = c :: rest → isTrimByte c = false := by
    intro c rest heq
    have hm := trimLeftWith_no_leading isTrimByte bs
    rw [heq] at hm; exact hm
  have hr_sub : trimLeftWith isTrimByte (trimLeftWith isTrimByte (trimLeftWith isTrimByte bs).reverse).reverse =
      (trimLeftWith isTrimByte (trimLeftWith isTrimByte bs).reverse).reverse := by
    cases hl : trimLeftWith isTrimByte bs with
    | nil => simp [trimLeftWith]
    | cons c rest =>
      have hc : isTrimByte c = false := hno_left c rest hl
      rw [List.reverse_cons]
      obtain ⟨us, hus⟩ := trimLeftWith_append_nonTrim hc rest.reverse
      rw [hus, List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp [trimLeftWith, hc]
  rw [hr_sub, List.reverse_reverse, trimLeftWith_idempotent]

theorem buildEmailKey_idempotent_when_bounded (email : List UInt8)
    (hb : (trimBytes email).length ≤ loginThrottleMaximumEmailByteCount) :
    buildEmailKey (buildEmailKey email) = buildEmailKey email := by
  unfold buildEmailKey
  rw [List.take_of_length_le hb, trimBytes_map_lower, trimBytes_idempotent]
  have hmap_len : (asciiToLowerBytes (trimBytes email)).length ≤ loginThrottleMaximumEmailByteCount := by
    simp [asciiToLowerBytes, hb]
  rw [List.take_of_length_le hmap_len]
  simp only [asciiToLowerBytes, List.map_map]
  congr 1
  funext b
  exact asciiLowerByte_idempotent b

theorem buildEmailKey_truncation_collision (e1 e2 : List UInt8)
    (h : (trimBytes e1).take loginThrottleMaximumEmailByteCount =
         (trimBytes e2).take loginThrottleMaximumEmailByteCount) :
    buildEmailKey e1 = buildEmailKey e2 := by
  unfold buildEmailKey
  rw [h]

-- IPv4 / IPv6 Address Parsing, Rendering, and Login Pair Key
def isDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39

def isXDigitByte (b : UInt8) : Bool :=
  (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39) ||
  (0x41 ≤ b.toNat ∧ b.toNat ≤ 0x46) ||
  (0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66)

def hexByteVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x41 ≤ b.toNat ∧ b.toNat ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else if 0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

def parseIPv4Loop : List UInt8 → Nat → Int → List UInt8 → Option (List UInt8)
  | [], compCount, currVal, acc =>
    if currVal < 0 ∨ compCount ≠ 3 then none
    else some (acc ++ [UInt8.ofNat currVal.toNat])
  | b :: rest, compCount, currVal, acc =>
    if b == 0x2e then
      if currVal < 0 ∨ compCount ≥ 4 then none
      else parseIPv4Loop rest (compCount + 1) (-1) (acc ++ [UInt8.ofNat currVal.toNat])
    else if !isDigitByte b then none
    else if currVal == 0 then none
    else
      let base : Int := if currVal < 0 then 0 else currVal
      let nextVal : Int := base * 10 + ((b.toNat : Int) - 48)
      if nextVal > 255 then none
      else parseIPv4Loop rest compCount nextVal acc

def parseIPv4 (bs : List UInt8) : Option AddressKey :=
  match parseIPv4Loop bs 0 (-1) [] with
  | some out => some { kind := .ipv4, bytes := out ++ List.replicate 12 0 }
  | none => none

def parseHexGroupAux : List UInt8 → Nat → Option Nat
  | [], acc => some acc
  | b :: rest, acc =>
    match hexByteVal b with
    | some d => parseHexGroupAux rest (acc * 16 + d)
    | none => none

def parseHexGroup (grp : List UInt8) : Option Nat :=
  if grp.length == 0 ∨ grp.length > 4 then none
  else parseHexGroupAux grp 0

def splitAtColonOrDot : List UInt8 → List UInt8 × Option UInt8 × List UInt8
  | [] => ([], none, [])
  | b :: rest =>
    if b == 0x3a ∨ b == 0x2e then ([], some b, rest)
    else
      let (grp, d, after) := splitAtColonOrDot rest
      (b :: grp, d, after)

theorem splitAtColonOrDot_len (xs : List UInt8) :
    (splitAtColonOrDot xs).2.2.length ≤ xs.length := by
  induction xs with
  | nil => simp [splitAtColonOrDot]
  | cons b rest ih =>
    simp only [splitAtColonOrDot]
    split
    · simp
    · simp only [List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)

theorem splitAtColonOrDot_cons_len (b : UInt8) (bs : List UInt8) :
    (splitAtColonOrDot (b :: bs)).2.2.length ≤ bs.length := by
  simp only [splitAtColonOrDot]
  split
  · simp
  · exact splitAtColonOrDot_len bs

def finalizeIPv6 (head tail : List Nat) (compIdx : Option Nat) : Option AddressKey :=
  let explicit := head.length + tail.length
  let ok := match compIdx with | some _ => explicit ≤ 7 | none => explicit == 8
  if !ok then none
  else
    let zeroCount := 8 - explicit
    let words := head ++ List.replicate zeroCount 0 ++ tail
    let bytes := words.flatMap (fun w => [UInt8.ofNat (w / 256), UInt8.ofNat (w % 256)])
    some { kind := .ipv6, bytes := bytes }

def parseIPv6LoopAux : Nat → List UInt8 → List Nat → List Nat → Option Nat → Option AddressKey
  | 0, _, _, _, _ => none
  | fuel + 1, rest, head, tail, compIdx =>
    match rest with
    | [] => finalizeIPv6 head tail compIdx
    | b :: bs =>
      if b == 0x3a then
        if compIdx.isSome then none
        else
          let comp' := some head.length
          if bs.isEmpty then finalizeIPv6 head tail comp'
          else parseIPv6LoopAux fuel bs head tail comp'
      else
        let res := splitAtColonOrDot (b :: bs)
        let grp := res.1
        let delim := res.2.1
        let after := res.2.2
        if delim == some 0x2e then
          match parseIPv4 (b :: bs) with
          | none => none
          | some v4 =>
            let explicit := head.length + tail.length
            let maxExplicit := if compIdx.isSome then 5 else 6
            if explicit > maxExplicit then none
            else
              let b0 := (v4.bytes.getD 0 0).toNat
              let b1 := (v4.bytes.getD 1 0).toNat
              let b2 := (v4.bytes.getD 2 0).toNat
              let b3 := (v4.bytes.getD 3 0).toNat
              let w0 := b0 * 256 + b1
              let w1 := b2 * 256 + b3
              finalizeIPv6 head (tail ++ [w0, w1]) compIdx
        else
          match parseHexGroup grp with
          | none => none
          | some w =>
            match compIdx with
            | some _ =>
              if tail.length ≥ 8 then none
              else
                let tail' := tail ++ [w]
                match delim with
                | some _ =>
                  if after.isEmpty then none
                  else parseIPv6LoopAux fuel after head tail' compIdx
                | none => finalizeIPv6 head tail' compIdx
            | none =>
              if head.length ≥ 8 then none
              else
                let head' := head ++ [w]
                match delim with
                | some _ =>
                  if after.isEmpty then none
                  else parseIPv6LoopAux fuel after head' tail compIdx
                | none => finalizeIPv6 head' tail compIdx

def parseIPv6Loop (rest : List UInt8) (head tail : List Nat) (compIdx : Option Nat) : Option AddressKey :=
  parseIPv6LoopAux (rest.length + 1) rest head tail compIdx

def parseIPv6 (bs : List UInt8) : Option AddressKey :=
  match bs with
  | [] => none
  | 0x3a :: rest =>
    match rest with
    | 0x3a :: tail =>
      if tail.isEmpty then some { kind := .ipv6, bytes := List.replicate 16 0 }
      else parseIPv6Loop tail [] [] (some 0)
    | _ => none
  | _ => parseIPv6Loop bs [] [] none

def ipv4MappedPrefix : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff]

def parseAddress (bs : List UInt8) : Option AddressKey :=
  let trimmed := trimLeftWith isSpaceTab bs
  if trimmed.isEmpty then none
  else
    match parseIPv4 trimmed with
    | some k => some k
    | none =>
      match parseIPv6 trimmed with
      | none => none
      | some k6 =>
        if k6.bytes.take 12 == ipv4MappedPrefix then
          some { kind := .ipv4, bytes := k6.bytes.drop 12 ++ List.replicate 12 0 }
        else
          some k6

def natToDecBytesAux (fuel n : Nat) (acc : List UInt8) : List UInt8 :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let d := UInt8.ofNat (48 + n % 10)
    if n < 10 then d :: acc
    else natToDecBytesAux fuel' (n / 10) (d :: acc)

def natToDecBytes (n : Nat) : List UInt8 :=
  natToDecBytesAux (n + 1) n []

def natToHexBytesAux (fuel n : Nat) (acc : List UInt8) : List UInt8 :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    let dig := n % 16
    let ch := if dig < 10 then UInt8.ofNat (48 + dig) else UInt8.ofNat (87 + dig)
    if n < 16 then ch :: acc
    else natToHexBytesAux fuel' (n / 16) (ch :: acc)

def natToHexBytes (n : Nat) : List UInt8 :=
  natToHexBytesAux (n + 1) n []

def renderAddressKey (k : AddressKey) : List UInt8 :=
  match k.kind with
  | .empty => []
  | .ipv4 =>
    natToDecBytes (k.bytes.getD 0 0).toNat ++ [0x2e] ++
    natToDecBytes (k.bytes.getD 1 0).toNat ++ [0x2e] ++
    natToDecBytes (k.bytes.getD 2 0).toNat ++ [0x2e] ++
    natToDecBytes (k.bytes.getD 3 0).toNat
  | .ipv6 =>
    let g (i : Nat) : List UInt8 :=
      natToHexBytes ((k.bytes.getD (i * 2) 0).toNat * 256 + (k.bytes.getD (i * 2 + 1) 0).toNat)
    g 0 ++ [0x3a] ++ g 1 ++ [0x3a] ++ g 2 ++ [0x3a] ++ g 3 ++ [0x3a] ++
    g 4 ++ [0x3a] ++ g 5 ++ [0x3a] ++ g 6 ++ [0x3a] ++ g 7

def buildLoginPairKey (callerAddress emailKey : List UInt8) : List UInt8 :=
  let callerKey := parseAddress callerAddress |>.getD { kind := .empty, bytes := List.replicate 16 0 }
  let bucketKey := buildBucketKey callerKey
  renderAddressKey bucketKey ++ [0x7c] ++ emailKey

-- Theorems for parseIPv4, parseIPv6, parseAddress, renderAddressKey, buildLoginPairKey
theorem parseIPv4Loop_len (bs : List UInt8) (cc : Nat) (cv : Int) (acc out : List UInt8)
    (hacc : acc.length = cc)
    (h : parseIPv4Loop bs cc cv acc = some out) : out.length = 4 := by
  induction bs generalizing cc cv acc with
  | nil =>
    simp only [parseIPv4Loop] at h
    by_cases hbad : cv < 0 ∨ cc ≠ 3
    · simp [hbad] at h
    · simp only [hbad, ↓reduceIte] at h
      have hopt := Option.some.inj h
      rw [← hopt, List.length_append, List.length_singleton, hacc]
      omega
  | cons b rest ih =>
    simp only [parseIPv4Loop] at h
    by_cases hdot : b == 0x2e
    · simp only [hdot, ↓reduceIte] at h
      by_cases hbad : cv < 0 ∨ cc ≥ 4
      · simp [hbad] at h
      · simp only [hbad, ↓reduceIte] at h
        exact ih (cc + 1) (-1) (acc ++ [UInt8.ofNat cv.toNat]) (by simp [hacc]) h
    · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdig : !isDigitByte b
      · simp [hdig] at h
      · simp only [hdig, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hz : cv == 0
        · simp [hz] at h
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgt : (if cv < 0 then 0 else cv) * 10 + ((b.toNat : Int) - 48) > 255
          · simp [hgt] at h
          · have h' : parseIPv4Loop rest cc ((if cv < 0 then 0 else cv) * 10 + ((b.toNat : Int) - 48)) acc = some out := by
              simpa [hgt] using h
            exact ih cc _ acc hacc h'

theorem parseIPv4_bytes_len (bs : List UInt8) (k : AddressKey) (h : parseIPv4 bs = some k) :
    k.kind = .ipv4 ∧ k.bytes.length = 16 := by
  unfold parseIPv4 at h
  cases hloop : parseIPv4Loop bs 0 (-1) [] with
  | none => simp [hloop] at h
  | some out =>
    simp only [hloop] at h
    have heq := Option.some.inj h
    subst heq
    have hout := parseIPv4Loop_len bs 0 (-1) [] out rfl hloop
    simp [hout]

theorem parseIPv4_rejects_empty : parseIPv4 [] = none := by
  decide

theorem parseIPv4_rejects_leading_zero (d : UInt8) (rest : List UInt8) (hd : isDigitByte d = true) :
    parseIPv4 (0x30 :: d :: rest) = none := by
  unfold parseIPv4 parseIPv4Loop
  have hdot1 : ((0x30 : UInt8) == 0x2e) = false := by decide
  have hdig1 : (!isDigitByte 0x30) = false := by decide
  have hdot2 : (d == 0x2e) = false := by
    unfold isDigitByte at hd; simp only [decide_eq_true_eq] at hd
    by_cases h : d == 0x2e
    · have : d = 0x2e := by simpa using h
      subst this; revert hd; decide
    · exact Bool.eq_false_iff.mpr (by simpa using h)
  have hdig2 : (!isDigitByte d) = false := by simp [hd]
  simp [hdot1, hdig1]
  unfold parseIPv4Loop
  simp [hdot2, hdig2]

theorem parseIPv6_rejects_empty : parseIPv6 [] = none := by
  decide

theorem parseIPv6_rejects_leading_single_colon (b : UInt8) (rest : List UInt8) (hb : b ≠ 0x3a) :
    parseIPv6 (0x3a :: b :: rest) = none := by
  unfold parseIPv6
  split
  · contradiction
  · next _ _ heq =>
    have heqb := (List.cons.inj heq).2
    rw [← heqb]
    split
    · next _ _ h58 => exact absurd (List.cons.inj h58).1 hb
    · rfl
  · next hnot => exact absurd rfl (hnot (b :: rest))

theorem finalizeIPv6_bytes_len (head tail : List Nat) (compIdx : Option Nat) (k : AddressKey)
    (h : finalizeIPv6 head tail compIdx = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  unfold finalizeIPv6 at h
  dsimp only at h
  have hexp : head.length + tail.length ≤ 8 ∧
      k = { kind := .ipv6,
            bytes := List.flatMap (fun w => [UInt8.ofNat (w / 256), UInt8.ofNat (w % 256)]) (head ++ List.replicate (8 - (head.length + tail.length)) 0 ++ tail) } := by
    cases compIdx with
    | some _ =>
      dsimp only at h
      by_cases h7 : head.length + tail.length ≤ 7
      · simp only [h7, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨by omega, (Option.some.inj h).symm⟩
      · simp only [h7, decide_false, Bool.not_false, ↓reduceIte] at h
        cases h
    | none =>
      dsimp only at h
      by_cases h8 : head.length + tail.length = 8
      · have h8' : (head.length + tail.length == 8) = true := beq_iff_eq.mpr h8
        simp only [h8', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨by omega, (Option.some.inj h).symm⟩
      · have h8' : (head.length + tail.length == 8) = false := by simp [h8]
        simp only [h8', Bool.not_false, ↓reduceIte] at h
        cases h
  rcases hexp with ⟨hle8, rfl⟩
  refine ⟨rfl, ?_⟩
  have hwords : (head ++ List.replicate (8 - (head.length + tail.length)) 0 ++ tail).length = 8 := by
    simp only [List.length_append, List.length_replicate]; omega
  have hflat : ∀ (ws : List Nat),
      (ws.flatMap (fun w => [UInt8.ofNat (w / 256), UInt8.ofNat (w % 256)])).length = 2 * ws.length := by
    intro ws; induction ws with
    | nil => rfl
    | cons w ws ih => simp [List.flatMap_cons, ih]; omega
  rw [hflat, hwords]

theorem parseIPv6LoopAux_bytes_len (fuel : Nat) (rest : List UInt8) (head tail : List Nat)
    (compIdx : Option Nat) (k : AddressKey)
    (h : parseIPv6LoopAux fuel rest head tail compIdx = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  induction fuel generalizing rest head tail compIdx with
  | zero => simp [parseIPv6LoopAux] at h
  | succ f ih =>
    cases rest with
    | nil =>
      simp only [parseIPv6LoopAux] at h
      exact finalizeIPv6_bytes_len head tail compIdx k h
    | cons b bs =>
      unfold parseIPv6LoopAux at h
      dsimp only at h
      by_cases hb : (b == 0x3a) = true
      · simp only [hb, ↓reduceIte] at h
        by_cases hc : compIdx.isSome = true
        · simp [hc] at h
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          by_cases he : bs.isEmpty = true
          · simp only [he, ↓reduceIte] at h
            exact finalizeIPv6_bytes_len head tail (some head.length) k h
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
            exact ih bs head tail (some head.length) h
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hdot : ((splitAtColonOrDot (b :: bs)).2.1 == some 0x2e) = true
        · simp only [hdot, ↓reduceIte] at h
          cases hp4 : parseIPv4 (b :: bs) with
          | none => simp [hp4] at h
          | some v4 =>
            simp only [hp4] at h
            by_cases hexp : head.length + tail.length > (if compIdx.isSome then 5 else 6)
            · simp [hexp] at h
            · simp only [hexp, ↓reduceIte] at h
              exact finalizeIPv6_bytes_len _ _ compIdx k h
        · simp only [hdot, Bool.false_eq_true, ↓reduceIte] at h
          cases hgrp : parseHexGroup (splitAtColonOrDot (b :: bs)).1 with
          | none => simp [hgrp] at h
          | some w =>
            simp only [hgrp] at h
            cases compIdx with
            | some c =>
              dsimp only at h
              by_cases ht : tail.length ≥ 8
              · simp [ht] at h
              · simp only [ht, ↓reduceIte] at h
                cases hdel : (splitAtColonOrDot (b :: bs)).2.1 with
                | none =>
                  simp only [hdel] at h
                  exact finalizeIPv6_bytes_len head (tail ++ [w]) (some c) k h
                | some dv =>
                  simp only [hdel] at h
                  by_cases ha : (splitAtColonOrDot (b :: bs)).2.2.isEmpty = true
                  · simp [ha] at h
                  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
                    exact ih _ head (tail ++ [w]) (some c) h
            | none =>
              dsimp only at h
              by_cases hh : head.length ≥ 8
              · simp [hh] at h
              · simp only [hh, ↓reduceIte] at h
                cases hdel : (splitAtColonOrDot (b :: bs)).2.1 with
                | none =>
                  simp only [hdel] at h
                  exact finalizeIPv6_bytes_len (head ++ [w]) tail none k h
                | some dv =>
                  simp only [hdel] at h
                  by_cases ha : (splitAtColonOrDot (b :: bs)).2.2.isEmpty = true
                  · simp [ha] at h
                  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
                    exact ih _ (head ++ [w]) tail none h

theorem parseIPv6_bytes_len (bs : List UInt8) (k : AddressKey) (h : parseIPv6 bs = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  unfold parseIPv6 at h
  split at h
  · cases h
  · split at h
    · next tail =>
      split at h
      · have heq := Option.some.inj h
        subst heq; decide
      · exact parseIPv6LoopAux_bytes_len _ tail [] [] (some 0) k h
    · cases h
  · exact parseIPv6LoopAux_bytes_len _ bs [] [] none k h

theorem parseIPv6Loop_rejects_second_compress (b : UInt8) (bs : List UInt8)
    (head tail : List Nat) (idx : Nat) (hb : b = 0x3a) :
    parseIPv6Loop (b :: bs) head tail (some idx) = none := by
  unfold parseIPv6Loop parseIPv6LoopAux
  subst hb
  simp

theorem parseIPv6_rejects_triple_colon (rest : List UInt8) :
    parseIPv6 (0x3a :: 0x3a :: 0x3a :: rest) = none := by
  unfold parseIPv6
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact parseIPv6Loop_rejects_second_compress 0x3a rest [] [] 0 rfl

theorem parseIPv6_rejects_double_compression :
    parseIPv6 [0x31, 0x3a, 0x3a, 0x32, 0x3a, 0x3a, 0x33] = none := by
  decide

theorem parseAddress_rejects_empty : parseAddress [] = none := by
  decide

theorem parseAddress_ignores_leading_space_tab (c : UInt8) (rest : List UInt8) (hc : isSpaceTab c = true) :
    parseAddress (c :: rest) = parseAddress rest := by
  unfold parseAddress
  rw [trimLeftWith_cons_trim hc]

theorem parseAddress_folds_ipv4_mapped_prefix (bs : List UInt8) (k6 : AddressKey)
    (hn4 : parseIPv4 (trimLeftWith isSpaceTab bs) = none)
    (hp6 : parseIPv6 (trimLeftWith isSpaceTab bs) = some k6)
    (hmap : k6.bytes.take 12 = ipv4MappedPrefix) :
    parseAddress bs = some { kind := .ipv4, bytes := k6.bytes.drop 12 ++ List.replicate 12 0 } := by
  unfold parseAddress
  have hne : (trimLeftWith isSpaceTab bs).isEmpty = false := by
    cases h : trimLeftWith isSpaceTab bs with
    | nil => rw [h] at hp6; simp [parseIPv6] at hp6
    | cons _ _ => rfl
  simp [hne, hn4, hp6, hmap]

theorem natToDecBytesAux_no_pipe (fuel n : Nat) (acc : List UInt8)
    (hacc : (0x7c : UInt8) ∉ acc) : (0x7c : UInt8) ∉ natToDecBytesAux fuel n acc := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ f ih =>
    simp only [natToDecBytesAux]
    have hd : UInt8.ofNat (48 + n % 10) ≠ 0x7c := by
      intro heq
      have h1 := congrArg UInt8.toNat heq
      have hl : (UInt8.ofNat (48 + n % 10)).toNat = 48 + n % 10 := by
        simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + n % 10 < 256)]
      have h7c : (0x7c : UInt8).toNat = 124 := by decide
      rw [hl, h7c] at h1
      omega
    split
    · intro hm
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hd hm.symm
      · exact hacc hm
    · apply ih
      intro hm
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hd hm.symm
      · exact hacc hm

theorem natToHexBytesAux_no_pipe (fuel n : Nat) (acc : List UInt8)
    (hacc : (0x7c : UInt8) ∉ acc) : (0x7c : UInt8) ∉ natToHexBytesAux fuel n acc := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ f ih =>
    simp only [natToHexBytesAux]
    have hch : (if n % 16 < 10 then UInt8.ofNat (48 + n % 16) else UInt8.ofNat (87 + n % 16)) ≠ 0x7c := by
      split
      · intro heq
        have h1 := congrArg UInt8.toNat heq
        have hl : (UInt8.ofNat (48 + n % 16)).toNat = 48 + n % 16 := by
          simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + n % 16 < 256)]
        have h7c : (0x7c : UInt8).toNat = 124 := by decide
        rw [hl, h7c] at h1; omega
      · intro heq
        have h1 := congrArg UInt8.toNat heq
        have hl : (UInt8.ofNat (87 + n % 16)).toNat = 87 + n % 16 := by
          simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 87 + n % 16 < 256)]
        have h7c : (0x7c : UInt8).toNat = 124 := by decide
        rw [hl, h7c] at h1; omega
    split
    · intro hm
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hch hm.symm
      · exact hacc hm
    · apply ih
      intro hm
      rw [List.mem_cons] at hm
      rcases hm with hm | hm
      · exact hch hm.symm
      · exact hacc hm

theorem renderAddressKey_no_pipe (k : AddressKey) :
    (0x7c : UInt8) ∉ renderAddressKey k := by
  unfold renderAddressKey
  cases k.kind
  · simp
  · simp only [List.mem_append, List.mem_singleton]
    intro h
    rcases h with ((((((h0 | hdot) | h1') | hdot2) | h2) | hdot3) | h3)
    · exact natToDecBytesAux_no_pipe _ _ _ (by simp) h0
    · cases hdot
    · exact natToDecBytesAux_no_pipe _ _ _ (by simp) h1'
    · cases hdot2
    · exact natToDecBytesAux_no_pipe _ _ _ (by simp) h2
    · cases hdot3
    · exact natToDecBytesAux_no_pipe _ _ _ (by simp) h3
  · simp only [List.mem_append, List.mem_singleton]
    intro h
    rcases h with (((((((((((((g0 | c0) | g1) | c1) | g2) | c2) | g3) | c3) | g4) | c4) | g5) | c5) | g6) | c6) | g7
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g0
    · cases c0
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g1
    · cases c1
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g2
    · cases c2
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g3
    · cases c3
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g4
    · cases c4
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g5
    · cases c5
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g6
    · cases c6
    · exact natToHexBytesAux_no_pipe _ _ _ (by simp) g7

theorem renderAddressKey_empty_is_empty (bytes : List UInt8) :
    renderAddressKey { kind := .empty, bytes := bytes } = [] := rfl

theorem buildLoginPairKey_contains_pipe (addr emailKey : List UInt8) :
    (0x7c : UInt8) ∈ buildLoginPairKey addr emailKey := by
  unfold buildLoginPairKey
  simp

theorem append_pipe_injective {p1 p2 s1 s2 : List UInt8}
    (hp1 : (0x7c : UInt8) ∉ p1) (hp2 : (0x7c : UInt8) ∉ p2)
    (heq : p1 ++ [0x7c] ++ s1 = p2 ++ [0x7c] ++ s2) : p1 = p2 ∧ s1 = s2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => simp_all
    | cons y ys =>
      simp only [List.nil_append, List.cons_append] at heq
      have hy : (0x7c : UInt8) = y := List.head_eq_of_cons_eq heq
      exfalso; apply hp2; rw [hy]; exact List.mem_cons_self
  | cons x xs ih =>
    cases p2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      have hx : x = (0x7c : UInt8) := List.head_eq_of_cons_eq heq
      exfalso; apply hp1; rw [← hx]; exact List.mem_cons_self
    | cons y ys =>
      simp only [List.cons_append] at heq
      have hxy := List.head_eq_of_cons_eq heq
      have htl := List.tail_eq_of_cons_eq heq
      have hxs : (0x7c : UInt8) ∉ xs := fun hm => hp1 (List.mem_cons_of_mem _ hm)
      have hys : (0x7c : UInt8) ∉ ys := fun hm => hp2 (List.mem_cons_of_mem _ hm)
      have ⟨h1, h2⟩ := ih hxs hys htl
      exact ⟨by rw [hxy, h1], h2⟩

theorem buildLoginPairKey_injective_components (a1 a2 e1 e2 : List UInt8)
    (heq : buildLoginPairKey a1 e1 = buildLoginPairKey a2 e2) :
    let k1 := buildBucketKey ((parseAddress a1).getD { kind := .empty, bytes := List.replicate 16 0 })
    let k2 := buildBucketKey ((parseAddress a2).getD { kind := .empty, bytes := List.replicate 16 0 })
    renderAddressKey k1 = renderAddressKey k2 ∧ e1 = e2 := by
  unfold buildLoginPairKey at heq
  exact append_pipe_injective (renderAddressKey_no_pipe _) (renderAddressKey_no_pipe _) heq

theorem buildLoginPairKey_ipv6_64_collapse (a1 a2 e : List UInt8) (b1 b2 : List UInt8)
    (hp1 : parseAddress a1 = some { kind := .ipv6, bytes := b1 })
    (hp2 : parseAddress a2 = some { kind := .ipv6, bytes := b2 })
    (hpref : b1.take 8 = b2.take 8) :
    buildLoginPairKey a1 e = buildLoginPairKey a2 e := by
  unfold buildLoginPairKey
  rw [hp1, hp2]
  simp [buildBucketKey, hpref]

theorem buildLoginPairKey_invalid_collapses (a e : List UInt8)
    (hnone : parseAddress a = none) :
    buildLoginPairKey a e = [0x7c] ++ e := by
  unfold buildLoginPairKey
  rw [hnone]
  rfl

-- ============================================================================
-- 6. Login Failure Window Counting & Thresholds
-- ============================================================================

structure LoginWindow where
  failureCount : Nat
  windowStart : Int
  deriving DecidableEq, Repr

def checkLoginWindowIsStale (w : LoginWindow) (now : Int) : Bool :=
  decide (now - w.windowStart ≥ loginThrottleWindowNs)

def evictStaleLoginWindows (entries : List (List UInt8 × LoginWindow)) (now : Int) :
    List (List UInt8 × LoginWindow) :=
  entries.filter (fun p => !checkLoginWindowIsStale p.2 now)

def countLoginFailureIntoWindow (w : LoginWindow) (now : Int) : LoginWindow :=
  if now - w.windowStart ≥ loginThrottleWindowNs then
    { failureCount := 1, windowStart := now }
  else
    { failureCount := w.failureCount + 1, windowStart := w.windowStart }

structure LoginThrottleState where
  pairTable : List (List UInt8 × LoginWindow)
  emailTable : List (List UInt8 × LoginWindow)
  blindStart : Option Int
  refusalCount : Nat
  maxPairs : Nat
  maxEmails : Nat
  deriving DecidableEq, Repr

def lookupLoginWindow (entries : List (List UInt8 × LoginWindow)) (k : List UInt8) : Option LoginWindow :=
  match entries with
  | [] => none
  | (k0, w0) :: rest => if k0 == k then some w0 else lookupLoginWindow rest k

def upsertLoginWindow (entries : List (List UInt8 × LoginWindow)) (k : List UInt8) (w : LoginWindow) :
    List (List UInt8 × LoginWindow) :=
  match entries with
  | [] => [(k, w)]
  | (k0, w0) :: rest => if k0 == k then (k0, w) :: rest else (k0, w0) :: upsertLoginWindow rest k w

def removeLoginWindow (entries : List (List UInt8 × LoginWindow)) (k : List UInt8) :
    List (List UInt8 × LoginWindow) :=
  entries.filter (fun p => p.1 != k)

def loginRetryAfterSeconds (elapsed : Int) : Int :=
  let clampedElapsed := max elapsed 0
  let remaining := loginThrottleWindowNs - clampedElapsed
  ((remaining / 1000000) / 1000) + 1

def checkIfLoginIsThrottled (s : LoginThrottleState) (callerAddr email : List UInt8) (now : Int) :
    Bool × Int :=
  if email.isEmpty then
    (false, 0)
  else
    match s.blindStart with
    | some bs =>
      let blindElapsed := now - bs
      if blindElapsed < loginThrottleWindowNs then
        (true, loginRetryAfterSeconds blindElapsed)
      else
        let emailKey := buildEmailKey email
        let pairKey := buildLoginPairKey callerAddr emailKey
        match lookupLoginWindow s.pairTable pairKey with
        | some pw =>
          let elapsed := now - pw.windowStart
          if pw.failureCount ≥ loginThrottleFailureLimit ∧ elapsed < loginThrottleWindowNs then
            (true, loginRetryAfterSeconds elapsed)
          else
            match lookupLoginWindow s.emailTable emailKey with
            | some ew =>
              let eElapsed := now - ew.windowStart
              if ew.failureCount ≥ loginThrottleEmailFailureLimit ∧ eElapsed < loginThrottleWindowNs then
                (true, loginRetryAfterSeconds eElapsed)
              else
                (false, 0)
            | none => (false, 0)
        | none =>
          match lookupLoginWindow s.emailTable emailKey with
          | some ew =>
            let eElapsed := now - ew.windowStart
            if ew.failureCount ≥ loginThrottleEmailFailureLimit ∧ eElapsed < loginThrottleWindowNs then
              (true, loginRetryAfterSeconds eElapsed)
            else
              (false, 0)
          | none => (false, 0)
    | none =>
      let emailKey := buildEmailKey email
      let pairKey := buildLoginPairKey callerAddr emailKey
      match lookupLoginWindow s.pairTable pairKey with
      | some pw =>
        let elapsed := now - pw.windowStart
        if pw.failureCount ≥ loginThrottleFailureLimit ∧ elapsed < loginThrottleWindowNs then
          (true, loginRetryAfterSeconds elapsed)
        else
          match lookupLoginWindow s.emailTable emailKey with
          | some ew =>
            let eElapsed := now - ew.windowStart
            if ew.failureCount ≥ loginThrottleEmailFailureLimit ∧ eElapsed < loginThrottleWindowNs then
              (true, loginRetryAfterSeconds eElapsed)
            else
              (false, 0)
          | none => (false, 0)
      | none =>
        match lookupLoginWindow s.emailTable emailKey with
        | some ew =>
          let eElapsed := now - ew.windowStart
          if ew.failureCount ≥ loginThrottleEmailFailureLimit ∧ eElapsed < loginThrottleWindowNs then
            (true, loginRetryAfterSeconds eElapsed)
          else
            (false, 0)
        | none => (false, 0)

def updateLoginEntryWithOverflow (entries : List (List UInt8 × LoginWindow)) (key : List UInt8)
    (now : Int) (maxCount : Nat) : List (List UInt8 × LoginWindow) × Bool :=
  match lookupLoginWindow entries key with
  | some pw => (upsertLoginWindow entries key (countLoginFailureIntoWindow pw now), false)
  | none =>
    if entries.length ≥ maxCount then (entries, true)
    else (upsertLoginWindow entries key (countLoginFailureIntoWindow { failureCount := 0, windowStart := now } now), false)

def updateLoginEntry (entries : List (List UInt8 × LoginWindow)) (key : List UInt8)
    (now : Int) (maxCount : Nat) : List (List UInt8 × LoginWindow) :=
  (updateLoginEntryWithOverflow entries key now maxCount).1

def saveLoginFailure (s : LoginThrottleState) (callerAddr email : List UInt8) (now : Int) :
    LoginThrottleState :=
  if email.isEmpty then s
  else if s.refusalCount > 0 then
    { s with refusalCount := s.refusalCount - 1, blindStart := some now }
  else
    let emailKey := buildEmailKey email
    let pairKey := buildLoginPairKey callerAddr emailKey
    let pt1 :=
      if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now
      else s.pairTable
    let (pt2, pairOverflow) := updateLoginEntryWithOverflow pt1 pairKey now s.maxPairs
    let et1 :=
      if s.emailTable.length ≥ s.maxEmails then evictStaleLoginWindows s.emailTable now
      else s.emailTable
    let (et2, emailOverflow) := updateLoginEntryWithOverflow et1 emailKey now s.maxEmails
    let blind' := if pairOverflow || emailOverflow then some now else s.blindStart
    { s with pairTable := pt2, emailTable := et2, blindStart := blind' }

def clearLoginFailures (s : LoginThrottleState) (callerAddr email : List UInt8) :
    LoginThrottleState :=
  if email.isEmpty then s
  else
    let emailKey := buildEmailKey email
    let pairKey := buildLoginPairKey callerAddr emailKey
    { s with pairTable := removeLoginWindow s.pairTable pairKey }

-- Theorems for checkLoginWindowIsStale
theorem checkLoginWindowIsStale_iff (w : LoginWindow) (now : Int) :
    checkLoginWindowIsStale w now = true ↔ now - w.windowStart ≥ loginThrottleWindowNs := by
  unfold checkLoginWindowIsStale
  simp

theorem checkLoginWindowIsStale_monotone (w : LoginWindow) (t1 t2 : Int)
    (hst : checkLoginWindowIsStale w t1 = true) (hle : t1 ≤ t2) :
    checkLoginWindowIsStale w t2 = true := by
  rw [checkLoginWindowIsStale_iff] at hst ⊢
  omega

theorem checkLoginWindowIsStale_boundary (w : LoginWindow) :
    checkLoginWindowIsStale w (w.windowStart + loginThrottleWindowNs - 1) = false ∧
    checkLoginWindowIsStale w (w.windowStart + loginThrottleWindowNs) = true := by
  unfold checkLoginWindowIsStale loginThrottleWindowNs
  constructor <;> simp <;> omega

-- Theorems for evictStaleLoginWindows
theorem evictStaleLoginWindows_sound (entries : List (List UInt8 × LoginWindow)) (now : Int)
    (k : List UInt8) (w : LoginWindow) (hmem : (k, w) ∈ evictStaleLoginWindows entries now) :
    checkLoginWindowIsStale w now = false := by
  unfold evictStaleLoginWindows at hmem
  rw [List.mem_filter] at hmem
  simpa using hmem.2

theorem evictStaleLoginWindows_complete (entries : List (List UInt8 × LoginWindow)) (now : Int)
    (k : List UInt8) (w : LoginWindow) (hmem : (k, w) ∈ entries)
    (hlive : checkLoginWindowIsStale w now = false) :
    (k, w) ∈ evictStaleLoginWindows entries now := by
  unfold evictStaleLoginWindows
  rw [List.mem_filter]
  exact ⟨hmem, by simp [hlive]⟩

theorem evictStaleLoginWindows_len_le (entries : List (List UInt8 × LoginWindow)) (now : Int) :
    (evictStaleLoginWindows entries now).length ≤ entries.length :=
  List.length_filter_le _ _

theorem evictStaleLoginWindows_idempotent (entries : List (List UInt8 × LoginWindow)) (now : Int) :
    evictStaleLoginWindows (evictStaleLoginWindows entries now) now = evictStaleLoginWindows entries now := by
  unfold evictStaleLoginWindows
  induction entries with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons]
    split
    · next h => simp [h, ih]
    · exact ih

-- Theorems for countLoginFailureIntoWindow
theorem countLoginFailure_resets_when_stale (w : LoginWindow) (now : Int)
    (hst : checkLoginWindowIsStale w now = true) :
    countLoginFailureIntoWindow w now = { failureCount := 1, windowStart := now } := by
  rw [checkLoginWindowIsStale_iff] at hst
  unfold countLoginFailureIntoWindow
  simp [hst]

theorem countLoginFailure_increments_when_fresh (w : LoginWindow) (now : Int)
    (hf : checkLoginWindowIsStale w now = false) :
    countLoginFailureIntoWindow w now = { failureCount := w.failureCount + 1, windowStart := w.windowStart } := by
  have hlt : ¬(now - w.windowStart ≥ loginThrottleWindowNs) := by
    intro h; rw [← checkLoginWindowIsStale_iff] at h; simp_all
  unfold countLoginFailureIntoWindow
  simp [hlt]

theorem countLoginFailure_positive (w : LoginWindow) (now : Int) :
    1 ≤ (countLoginFailureIntoWindow w now).failureCount := by
  unfold countLoginFailureIntoWindow
  split <;> dsimp only <;> omega

theorem countLoginFailure_five_reaches_limit (t0 : Int) :
    let w0 : LoginWindow := { failureCount := 0, windowStart := t0 }
    let w5 := (countLoginFailureIntoWindow
      (countLoginFailureIntoWindow
        (countLoginFailureIntoWindow
          (countLoginFailureIntoWindow
            (countLoginFailureIntoWindow w0 t0) t0) t0) t0) t0)
    w5.failureCount = loginThrottleFailureLimit := by
  unfold countLoginFailureIntoWindow loginThrottleWindowNs loginThrottleFailureLimit
  simp

-- Theorems for checkIfLoginIsThrottled, saveLoginFailure, clearLoginFailures
theorem checkIfLoginIsThrottled_empty_email_false (s : LoginThrottleState) (addr : List UInt8) (now : Int) :
    checkIfLoginIsThrottled s addr [] now = (false, 0) := by
  simp [checkIfLoginIsThrottled]

theorem loginRetryAfterSeconds_in_bounds (elapsed : Int) (hlt : elapsed < loginThrottleWindowNs) :
    1 ≤ loginRetryAfterSeconds elapsed ∧ loginRetryAfterSeconds elapsed ≤ loginThrottleMaxRetryAfter := by
  unfold loginRetryAfterSeconds loginThrottleWindowNs loginThrottleMaxRetryAfter
  dsimp only
  simp only [loginThrottleWindowNs] at hlt
  omega

theorem loginRetryAfterSeconds_negative_clamped (elapsed : Int) (hle : elapsed ≤ 0) :
    loginRetryAfterSeconds elapsed = loginThrottleMaxRetryAfter := by
  unfold loginRetryAfterSeconds loginThrottleWindowNs loginThrottleMaxRetryAfter
  dsimp only
  have hmax : max elapsed 0 = 0 := by omega
  rw [hmax]
  decide

theorem checkIfLoginIsThrottled_blind_latch_fails_closed (s : LoginThrottleState)
    (addr email : List UInt8) (bs now : Int)
    (hne : email ≠ []) (hbs : s.blindStart = some bs)
    (hlt : now - bs < loginThrottleWindowNs) :
    let (throttled, retry) := checkIfLoginIsThrottled s addr email now
    throttled = true ∧ retry = loginRetryAfterSeconds (now - bs) ∧
    1 ≤ retry ∧ retry ≤ loginThrottleMaxRetryAfter := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  unfold checkIfLoginIsThrottled
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hbs, hlt]
  exact ⟨trivial, trivial, loginRetryAfterSeconds_in_bounds (now - bs) hlt⟩

theorem checkIfLoginIsThrottled_pair_limit_throttles (s : LoginThrottleState)
    (addr email : List UInt8) (pw : LoginWindow) (now : Int)
    (hne : email ≠ []) (hnoBlind : s.blindStart = none)
    (hpw : lookupLoginWindow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) = some pw)
    (hcnt : pw.failureCount ≥ loginThrottleFailureLimit)
    (hwin : now - pw.windowStart < loginThrottleWindowNs) :
    let (throttled, retry) := checkIfLoginIsThrottled s addr email now
    throttled = true ∧ retry = loginRetryAfterSeconds (now - pw.windowStart) ∧
    1 ≤ retry ∧ retry ≤ loginThrottleMaxRetryAfter := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  unfold checkIfLoginIsThrottled
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hnoBlind, hpw, hcnt, hwin, and_self]
  exact ⟨trivial, trivial, loginRetryAfterSeconds_in_bounds (now - pw.windowStart) hwin⟩

theorem checkIfLoginIsThrottled_email_limit_throttles (s : LoginThrottleState)
    (addr email : List UInt8) (ew : LoginWindow) (now : Int)
    (hne : email ≠ []) (hnoBlind : s.blindStart = none)
    (hnoPair : lookupLoginWindow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) = none)
    (hew : lookupLoginWindow s.emailTable (buildEmailKey email) = some ew)
    (hcnt : ew.failureCount ≥ loginThrottleEmailFailureLimit)
    (hwin : now - ew.windowStart < loginThrottleWindowNs) :
    let (throttled, retry) := checkIfLoginIsThrottled s addr email now
    throttled = true ∧ retry = loginRetryAfterSeconds (now - ew.windowStart) ∧
    1 ≤ retry ∧ retry ≤ loginThrottleMaxRetryAfter := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  unfold checkIfLoginIsThrottled
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hnoBlind, hnoPair, hew, hcnt, hwin, and_self]
  exact ⟨trivial, trivial, loginRetryAfterSeconds_in_bounds (now - ew.windowStart) hwin⟩

theorem checkIfLoginIsThrottled_under_limits_allows (s : LoginThrottleState)
    (addr email : List UInt8) (pw ew : LoginWindow) (now : Int)
    (hne : email ≠ []) (hnoBlind : s.blindStart = none)
    (hpw : lookupLoginWindow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) = some pw)
    (hew : lookupLoginWindow s.emailTable (buildEmailKey email) = some ew)
    (hpOk : pw.failureCount < loginThrottleFailureLimit)
    (heOk : ew.failureCount < loginThrottleEmailFailureLimit) :
    checkIfLoginIsThrottled s addr email now = (false, 0) := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hp_not : ¬(pw.failureCount ≥ loginThrottleFailureLimit ∧ now - pw.windowStart < loginThrottleWindowNs) := by omega
  have he_not : ¬(ew.failureCount ≥ loginThrottleEmailFailureLimit ∧ now - ew.windowStart < loginThrottleWindowNs) := by omega
  unfold checkIfLoginIsThrottled
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hnoBlind, hpw, hp_not, hew, he_not]

theorem saveLoginFailure_empty_email_noop (s : LoginThrottleState) (addr : List UInt8) (now : Int) :
    saveLoginFailure s addr [] now = s := by
  simp [saveLoginFailure]

theorem saveLoginFailure_refusal_sets_blind_latch (s : LoginThrottleState) (addr email : List UInt8) (now : Int)
    (hne : email ≠ []) (href : 0 < s.refusalCount) :
    let s' := saveLoginFailure s addr email now
    s'.blindStart = some now ∧ s'.refusalCount = s.refusalCount - 1 := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  unfold saveLoginFailure
  simp [hne_b, href]

theorem upsertLoginWindow_length_found (xs : List (List UInt8 × LoginWindow)) (k : List UInt8) (w : LoginWindow)
    {pw : LoginWindow} (hlu : lookupLoginWindow xs k = some pw) :
    (upsertLoginWindow xs k w).length = xs.length := by
  induction xs with
  | nil => simp [lookupLoginWindow] at hlu
  | cons hd tl ih =>
    rcases hd with ⟨k0, w0⟩
    simp only [lookupLoginWindow, upsertLoginWindow] at hlu ⊢
    by_cases heq : k0 == k
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlu ⊢
      rw [ih hlu]

theorem upsertLoginWindow_length_none (xs : List (List UInt8 × LoginWindow)) (k : List UInt8) (w : LoginWindow)
    (hlu : lookupLoginWindow xs k = none) :
    (upsertLoginWindow xs k w).length = xs.length + 1 := by
  induction xs with
  | nil => simp [upsertLoginWindow]
  | cons hd tl ih =>
    rcases hd with ⟨k0, w0⟩
    simp only [lookupLoginWindow, upsertLoginWindow] at hlu ⊢
    by_cases heq : k0 == k
    · simp [heq] at hlu
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hlu ⊢
      rw [ih hlu]

theorem updateLoginEntry_len_le (xs : List (List UInt8 × LoginWindow)) (k : List UInt8)
    (now : Int) (m : Nat) (hle : xs.length ≤ m) :
    (updateLoginEntry xs k now m).length ≤ m := by
  unfold updateLoginEntry updateLoginEntryWithOverflow
  split
  · next pw hlu =>
    simp only
    rw [upsertLoginWindow_length_found xs k _ hlu]
    exact hle
  · next hlu =>
    split
    · exact hle
    · simp only
      rw [upsertLoginWindow_length_none xs k _ hlu]
      omega

theorem saveLoginFailure_respects_ceiling (s : LoginThrottleState) (addr email : List UInt8) (now : Int)
    (hpLe : s.pairTable.length ≤ s.maxPairs)
    (heLe : s.emailTable.length ≤ s.maxEmails) :
    let s' := saveLoginFailure s addr email now
    s'.pairTable.length ≤ s.maxPairs ∧ s'.emailTable.length ≤ s.maxEmails := by
  unfold saveLoginFailure
  dsimp only
  by_cases hem : email.isEmpty = true
  · simp [hem, hpLe, heLe]
  · simp only [hem, Bool.false_eq_true, ↓reduceIte]
    by_cases href : s.refusalCount > 0
    · simp [href, hpLe, heLe]
    · simp only [href, ↓reduceIte]
      have hpt1 : (if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now else s.pairTable).length ≤ s.maxPairs := by
        split
        · exact Nat.le_trans (evictStaleLoginWindows_len_le _ _) hpLe
        · exact hpLe
      have het1 : (if s.emailTable.length ≥ s.maxEmails then evictStaleLoginWindows s.emailTable now else s.emailTable).length ≤ s.maxEmails := by
        split
        · exact Nat.le_trans (evictStaleLoginWindows_len_le _ _) heLe
        · exact heLe
      have h1 := updateLoginEntry_len_le
        (if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now else s.pairTable)
        (buildLoginPairKey addr (buildEmailKey email)) now s.maxPairs hpt1
      have h2 := updateLoginEntry_len_le
        (if s.emailTable.length ≥ s.maxEmails then evictStaleLoginWindows s.emailTable now else s.emailTable)
        (buildEmailKey email) now s.maxEmails het1
      unfold updateLoginEntry at h1 h2
      exact ⟨h1, h2⟩

theorem lookup_upsertLoginWindow_self (xs : List (List UInt8 × LoginWindow)) (k : List UInt8) (w : LoginWindow) :
    lookupLoginWindow (upsertLoginWindow xs k w) k = some w := by
  induction xs with
  | nil => simp [upsertLoginWindow, lookupLoginWindow]
  | cons hd tl ih =>
    rcases hd with ⟨k0, w0⟩
    simp only [upsertLoginWindow]
    by_cases heq : k0 == k
    · have hk : k0 = k := by simpa using heq
      subst hk
      simp [lookupLoginWindow]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, lookupLoginWindow]
      exact ih

theorem saveLoginFailure_records_pair_and_email (s : LoginThrottleState) (addr email : List UInt8) (now : Int)
    (hne : email ≠ []) (href : s.refusalCount = 0)
    (hpLt : s.pairTable.length < s.maxPairs) (heLt : s.emailTable.length < s.maxEmails) :
    let s' := saveLoginFailure s addr email now
    let ek := buildEmailKey email
    let pk := buildLoginPairKey addr ek
    (∃ pw, lookupLoginWindow s'.pairTable pk = some pw ∧ 1 ≤ pw.failureCount) ∧
    (∃ ew, lookupLoginWindow s'.emailTable ek = some ew ∧ 1 ≤ ew.failureCount) := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hp_not : ¬(s.pairTable.length ≥ s.maxPairs) := by omega
  have he_not : ¬(s.emailTable.length ≥ s.maxEmails) := by omega
  have href_not : ¬(s.refusalCount > 0) := by omega
  unfold saveLoginFailure
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not, he_not]
  constructor
  · unfold updateLoginEntryWithOverflow
    split
    · next pw _ =>
      exact ⟨countLoginFailureIntoWindow pw now, lookup_upsertLoginWindow_self _ _ _, countLoginFailure_positive pw now⟩
    · simp only [hp_not, ↓reduceIte]
      exact ⟨_, lookup_upsertLoginWindow_self _ _ _, countLoginFailure_positive _ now⟩
  · unfold updateLoginEntryWithOverflow
    split
    · next ew _ =>
      exact ⟨countLoginFailureIntoWindow ew now, lookup_upsertLoginWindow_self _ _ _, countLoginFailure_positive ew now⟩
    · simp only [he_not, ↓reduceIte]
      exact ⟨_, lookup_upsertLoginWindow_self _ _ _, countLoginFailure_positive _ now⟩

theorem saveLoginFailure_capacity_exceeded_sets_blind_latch
    (s : LoginThrottleState) (addr email : List UInt8) (now : Int)
    (hne : email ≠ [])
    (hpFull : (if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now else s.pairTable).length ≥ s.maxPairs)
    (hpMiss : lookupLoginWindow (if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now else s.pairTable) (buildLoginPairKey addr (buildEmailKey email)) = none) :
    (saveLoginFailure s addr email now).blindStart = some now := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  unfold saveLoginFailure
  simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
  by_cases href : s.refusalCount > 0
  · simp [href]
  · simp only [href, ↓reduceIte]
    have hov : (updateLoginEntryWithOverflow
        (if s.pairTable.length ≥ s.maxPairs then evictStaleLoginWindows s.pairTable now else s.pairTable)
        (buildLoginPairKey addr (buildEmailKey email)) now s.maxPairs).2 = true := by
      unfold updateLoginEntryWithOverflow
      simp [hpMiss, hpFull]
    simp [hov]

theorem clearLoginFailures_empty_email_noop (s : LoginThrottleState) (addr : List UInt8) :
    clearLoginFailures s addr [] = s := by
  simp [clearLoginFailures]

theorem clearLoginFailures_preserves_email_table (s : LoginThrottleState) (addr email : List UInt8) :
    (clearLoginFailures s addr email).emailTable = s.emailTable := by
  unfold clearLoginFailures
  split <;> rfl

theorem lookupLoginWindow_remove_self (entries : List (List UInt8 × LoginWindow)) (k : List UInt8) :
    lookupLoginWindow (removeLoginWindow entries k) k = none := by
  unfold removeLoginWindow
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k0, w0⟩
    simp only [List.filter_cons]
    by_cases heq : k0 == k
    · have hne' : (k0 != k) = false := by simp [bne, heq]
      simp [hne', ih]
    · have hne' : (k0 != k) = true := by simp [bne, heq]
      simp [hne', lookupLoginWindow, heq, ih]

theorem clearLoginFailures_unthrottles_pair_only (s : LoginThrottleState) (addr email : List UInt8)
    (now : Int) (hne : email ≠ []) (hnoBlind : s.blindStart = none)
    (hnoEmail : lookupLoginWindow s.emailTable (buildEmailKey email) = none) :
    checkIfLoginIsThrottled (clearLoginFailures s addr email) addr email now = (false, 0) := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hrem := lookupLoginWindow_remove_self s.pairTable (buildLoginPairKey addr (buildEmailKey email))
  unfold clearLoginFailures checkIfLoginIsThrottled
  simp [hne_b, hnoBlind, hrem, hnoEmail]

private theorem lookupLoginWindow_evict_live (entries : List (List UInt8 × LoginWindow))
    (k : List UInt8) (w : LoginWindow) (now : Int)
    (hlu : lookupLoginWindow entries k = some w)
    (hlive : checkLoginWindowIsStale w now = false) :
    lookupLoginWindow (evictStaleLoginWindows entries now) k = some w := by
  unfold evictStaleLoginWindows
  induction entries with
  | nil => simp [lookupLoginWindow] at hlu
  | cons hd tl ih =>
    rcases hd with ⟨k0, w0⟩
    simp only [lookupLoginWindow, List.filter_cons] at hlu ⊢
    by_cases heq : k0 == k
    · simp only [heq, ↓reduceIte] at hlu
      have hw : w0 = w := Option.some.inj hlu
      subst hw
      have hkeep : (!checkLoginWindowIsStale w0 now) = true := by simp [hlive]
      simp [hkeep, lookupLoginWindow, heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlu
      by_cases hk : (!checkLoginWindowIsStale w0 now) = true
      · simp [hk, lookupLoginWindow, heq, ih hlu]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ih hlu

private theorem updateLoginEntryWithOverflow_live_some (entries : List (List UInt8 × LoginWindow))
    (k : List UInt8) (w : LoginWindow) (now : Int) (maxCount : Nat)
    (hlu : lookupLoginWindow entries k = some w)
    (hlive : checkLoginWindowIsStale w now = false) :
    let prep := if entries.length ≥ maxCount then evictStaleLoginWindows entries now else entries
    (updateLoginEntryWithOverflow prep k now maxCount).2 = false ∧
    lookupLoginWindow (updateLoginEntryWithOverflow prep k now maxCount).1 k =
      some { failureCount := w.failureCount + 1, windowStart := w.windowStart } := by
  intro prep
  have hprep : lookupLoginWindow prep k = some w := by
    dsimp only [prep]
    split
    · exact lookupLoginWindow_evict_live entries k w now hlu hlive
    · exact hlu
  have hcf := countLoginFailure_increments_when_fresh w now hlive
  unfold updateLoginEntryWithOverflow
  rw [hprep]
  dsimp only
  rw [hcf, lookup_upsertLoginWindow_self]
  exact ⟨rfl, rfl⟩

private theorem countLoginFailure_fresh_at_now (w : LoginWindow) (t0 : Int) :
    checkLoginWindowIsStale (countLoginFailureIntoWindow w t0) t0 = false := by
  by_cases hst : checkLoginWindowIsStale w t0 = true
  · rw [countLoginFailure_resets_when_stale w t0 hst]
    unfold checkLoginWindowIsStale loginThrottleWindowNs; simp
  · have hfr := Bool.eq_false_iff.mpr hst
    rw [countLoginFailure_increments_when_fresh w t0 hfr]
    unfold checkLoginWindowIsStale loginThrottleWindowNs at hfr ⊢
    exact hfr

private theorem saveLoginFailure_maxPairs (s : LoginThrottleState) (addr email : List UInt8) (now : Int) :
    (saveLoginFailure s addr email now).maxPairs = s.maxPairs := by
  unfold saveLoginFailure
  split
  · rfl
  · split <;> rfl

private theorem saveLoginFailure_maxEmails (s : LoginThrottleState) (addr email : List UInt8) (now : Int) :
    (saveLoginFailure s addr email now).maxEmails = s.maxEmails := by
  unfold saveLoginFailure
  split
  · rfl
  · split <;> rfl

private theorem saveLoginFailure_pair_step_none (s : LoginThrottleState) (addr email : List UInt8) (t0 : Int)
    (hne : email ≠ []) (href : s.refusalCount = 0) (hnoBlind : s.blindStart = none)
    (hpLt : s.pairTable.length < s.maxPairs) (heLt : s.emailTable.length < s.maxEmails)
    (hnone : lookupLoginWindow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) = none) :
    let s' := saveLoginFailure s addr email t0
    s'.refusalCount = 0 ∧ s'.blindStart = none ∧
    s'.pairTable.length ≤ s'.maxPairs ∧ s'.emailTable.length ≤ s'.maxEmails ∧
    lookupLoginWindow s'.pairTable (buildLoginPairKey addr (buildEmailKey email)) =
      some { failureCount := 1, windowStart := t0 } ∧
    ∃ ew, lookupLoginWindow s'.emailTable (buildEmailKey email) = some ew ∧
      checkLoginWindowIsStale ew t0 = false := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hp_not : ¬(s.pairTable.length ≥ s.maxPairs) := by omega
  have he_not : ¬(s.emailTable.length ≥ s.maxEmails) := by omega
  have href_not : ¬(s.refusalCount > 0) := by omega
  have hcf : countLoginFailureIntoWindow { failureCount := 0, windowStart := t0 } t0 =
      { failureCount := 1, windowStart := t0 } := by
    unfold countLoginFailureIntoWindow loginThrottleWindowNs; simp
  have hce : (updateLoginEntryWithOverflow s.emailTable (buildEmailKey email) t0 s.maxEmails).2 = false := by
    unfold updateLoginEntryWithOverflow
    split
    · rfl
    · simp [he_not]
  have hcp : (updateLoginEntryWithOverflow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) t0 s.maxPairs).2 = false := by
    unfold updateLoginEntryWithOverflow; simp [hp_not, hnone]
  have ⟨hpLen, heLen⟩ := saveLoginFailure_respects_ceiling s addr email t0 (by omega) (by omega)
  refine ⟨?_, ?_, by rw [saveLoginFailure_maxPairs]; exact hpLen, by rw [saveLoginFailure_maxEmails]; exact heLen, ?_, ?_⟩
  · unfold saveLoginFailure; simp [hne_b, href]
  · unfold saveLoginFailure; simp [hne_b, href_not, hp_not, he_not, hcp, hce, hnoBlind]
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not, hnone, updateLoginEntryWithOverflow]
    rw [hcf, lookup_upsertLoginWindow_self]
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, he_not]
    unfold updateLoginEntryWithOverflow
    split
    · next ew _ =>
      rw [lookup_upsertLoginWindow_self]
      exact ⟨_, rfl, countLoginFailure_fresh_at_now ew t0⟩
    · simp only [he_not, ↓reduceIte]
      rw [lookup_upsertLoginWindow_self]
      exact ⟨_, rfl, countLoginFailure_fresh_at_now _ t0⟩

private theorem saveLoginFailure_pair_step_some (s : LoginThrottleState) (addr email : List UInt8) (t0 : Int)
    (k : Nat)
    (hne : email ≠ []) (href : s.refusalCount = 0) (hnoBlind : s.blindStart = none)
    (hpLe : s.pairTable.length ≤ s.maxPairs) (heLe : s.emailTable.length ≤ s.maxEmails)
    (hpSome : lookupLoginWindow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) =
      some { failureCount := k, windowStart := t0 })
    (heLive : ∃ ew, lookupLoginWindow s.emailTable (buildEmailKey email) = some ew ∧
      checkLoginWindowIsStale ew t0 = false) :
    let s' := saveLoginFailure s addr email t0
    s'.refusalCount = 0 ∧ s'.blindStart = none ∧
    s'.pairTable.length ≤ s'.maxPairs ∧ s'.emailTable.length ≤ s'.maxEmails ∧
    lookupLoginWindow s'.pairTable (buildLoginPairKey addr (buildEmailKey email)) =
      some { failureCount := k + 1, windowStart := t0 } ∧
    ∃ ew', lookupLoginWindow s'.emailTable (buildEmailKey email) = some ew' ∧
      checkLoginWindowIsStale ew' t0 = false := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have href_not : ¬(s.refusalCount > 0) := by omega
  have hliveP : checkLoginWindowIsStale { failureCount := k, windowStart := t0 } t0 = false := by
    unfold checkLoginWindowIsStale loginThrottleWindowNs; simp
  obtain ⟨ew, hewLu, hewLive⟩ := heLive
  have hp_upd := updateLoginEntryWithOverflow_live_some s.pairTable (buildLoginPairKey addr (buildEmailKey email))
    { failureCount := k, windowStart := t0 } t0 s.maxPairs hpSome hliveP
  have he_upd := updateLoginEntryWithOverflow_live_some s.emailTable (buildEmailKey email)
    ew t0 s.maxEmails hewLu hewLive
  have ⟨hpLen, heLen⟩ := saveLoginFailure_respects_ceiling s addr email t0 hpLe heLe
  refine ⟨?_, ?_, by rw [saveLoginFailure_maxPairs]; exact hpLen, by rw [saveLoginFailure_maxEmails]; exact heLen, ?_, ?_⟩
  · unfold saveLoginFailure; simp [hne_b, href]
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not]
    rw [hp_upd.1, he_upd.1]
    simpa using hnoBlind
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not]
    exact hp_upd.2
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not]
    rw [he_upd.2]
    exact ⟨_, rfl, by unfold checkLoginWindowIsStale at hewLive ⊢; exact hewLive⟩

theorem loginThrottle_five_ips_same_64_throttles_subnet (s0 : LoginThrottleState)
    (a1 a2 a3 a4 a5 a6 email : List UInt8) (b1 b2 b3 b4 b5 b6 : List UInt8) (t0 now : Int)
    (hne : email ≠ []) (href : s0.refusalCount = 0) (hnoBlind : s0.blindStart = none)
    (hpLt : s0.pairTable.length < s0.maxPairs) (heLt : s0.emailTable.length < s0.maxEmails)
    (hp1 : parseAddress a1 = some { kind := .ipv6, bytes := b1 })
    (hp2 : parseAddress a2 = some { kind := .ipv6, bytes := b2 })
    (hp3 : parseAddress a3 = some { kind := .ipv6, bytes := b3 })
    (hp4 : parseAddress a4 = some { kind := .ipv6, bytes := b4 })
    (hp5 : parseAddress a5 = some { kind := .ipv6, bytes := b5 })
    (hp6 : parseAddress a6 = some { kind := .ipv6, bytes := b6 })
    (h16 : b1.take 8 = b6.take 8) (h26 : b2.take 8 = b6.take 8)
    (h36 : b3.take 8 = b6.take 8) (h46 : b4.take 8 = b6.take 8) (h56 : b5.take 8 = b6.take 8)
    (hnone : lookupLoginWindow s0.pairTable (buildLoginPairKey a6 (buildEmailKey email)) = none)
    (hwin : now - t0 < loginThrottleWindowNs) :
    let s1 := saveLoginFailure s0 a1 email t0
    let s2 := saveLoginFailure s1 a2 email t0
    let s3 := saveLoginFailure s2 a3 email t0
    let s4 := saveLoginFailure s3 a4 email t0
    let s5 := saveLoginFailure s4 a5 email t0
    let (throttled, retry) := checkIfLoginIsThrottled s5 a6 email now
    throttled = true ∧ retry = loginRetryAfterSeconds (now - t0) ∧
    1 ≤ retry ∧ retry ≤ loginThrottleMaxRetryAfter := by
  have hk1 := buildLoginPairKey_ipv6_64_collapse a1 a6 (buildEmailKey email) b1 b6 hp1 hp6 h16
  have hk2 := buildLoginPairKey_ipv6_64_collapse a2 a6 (buildEmailKey email) b2 b6 hp2 hp6 h26
  have hk3 := buildLoginPairKey_ipv6_64_collapse a3 a6 (buildEmailKey email) b3 b6 hp3 hp6 h36
  have hk4 := buildLoginPairKey_ipv6_64_collapse a4 a6 (buildEmailKey email) b4 b6 hp4 hp6 h46
  have hk5 := buildLoginPairKey_ipv6_64_collapse a5 a6 (buildEmailKey email) b5 b6 hp5 hp6 h56
  have hs1 := saveLoginFailure_pair_step_none s0 a1 email t0 hne href hnoBlind hpLt heLt (by rw [hk1]; exact hnone)
  rw [hk1] at hs1
  have hs2 := saveLoginFailure_pair_step_some _ a2 email t0 1 hne hs1.1 hs1.2.1 hs1.2.2.1 hs1.2.2.2.1
    (by rw [hk2]; exact hs1.2.2.2.2.1) hs1.2.2.2.2.2
  rw [hk2] at hs2
  have hs3 := saveLoginFailure_pair_step_some _ a3 email t0 2 hne hs2.1 hs2.2.1 hs2.2.2.1 hs2.2.2.2.1
    (by rw [hk3]; exact hs2.2.2.2.2.1) hs2.2.2.2.2.2
  rw [hk3] at hs3
  have hs4 := saveLoginFailure_pair_step_some _ a4 email t0 3 hne hs3.1 hs3.2.1 hs3.2.2.1 hs3.2.2.2.1
    (by rw [hk4]; exact hs3.2.2.2.2.1) hs3.2.2.2.2.2
  rw [hk4] at hs4
  have hs5 := saveLoginFailure_pair_step_some _ a5 email t0 4 hne hs4.1 hs4.2.1 hs4.2.2.1 hs4.2.2.2.1
    (by rw [hk5]; exact hs4.2.2.2.2.1) hs4.2.2.2.2.2
  rw [hk5] at hs5
  have hcnt : (1 + 1 + 1 + 1 + 1 : Nat) ≥ loginThrottleFailureLimit := by decide
  exact checkIfLoginIsThrottled_pair_limit_throttles _ a6 email { failureCount := 5, windowStart := t0 } now
    hne hs5.2.1 hs5.2.2.2.2.1 hcnt hwin

def saveLoginFailureList (s : LoginThrottleState) (addrs : List (List UInt8))
    (email : List UInt8) (now : Int) : LoginThrottleState :=
  addrs.foldl (fun st a => saveLoginFailure st a email now) s

private theorem saveLoginFailure_step_email_live (s : LoginThrottleState) (addr email : List UInt8) (t0 : Int)
    (k : Nat) (hne : email ≠ []) (href : s.refusalCount = 0) (hnoBlind : s.blindStart = none)
    (hpLt : s.pairTable.length < s.maxPairs) (heLe : s.emailTable.length ≤ s.maxEmails)
    (heSome : lookupLoginWindow s.emailTable (buildEmailKey email) = some { failureCount := k, windowStart := t0 }) :
    let s' := saveLoginFailure s addr email t0
    s'.refusalCount = 0 ∧ s'.blindStart = none ∧
    s'.pairTable.length ≤ s.pairTable.length + 1 ∧
    s'.maxPairs = s.maxPairs ∧ s'.emailTable.length ≤ s'.maxEmails ∧
    lookupLoginWindow s'.emailTable (buildEmailKey email) = some { failureCount := k + 1, windowStart := t0 } := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hp_not : ¬(s.pairTable.length ≥ s.maxPairs) := by omega
  have href_not : ¬(s.refusalCount > 0) := by omega
  have hliveE : checkLoginWindowIsStale { failureCount := k, windowStart := t0 } t0 = false := by
    unfold checkLoginWindowIsStale loginThrottleWindowNs; simp
  have he_upd := updateLoginEntryWithOverflow_live_some s.emailTable (buildEmailKey email)
    { failureCount := k, windowStart := t0 } t0 s.maxEmails heSome hliveE
  have hp_ov : (updateLoginEntryWithOverflow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) t0 s.maxPairs).2 = false := by
    unfold updateLoginEntryWithOverflow
    split
    · rfl
    · simp [hp_not]
  have hp_len : (updateLoginEntryWithOverflow s.pairTable (buildLoginPairKey addr (buildEmailKey email)) t0 s.maxPairs).1.length ≤
      s.pairTable.length + 1 := by
    unfold updateLoginEntryWithOverflow
    split
    · next pw hlu =>
      simp only; rw [upsertLoginWindow_length_found _ _ _ hlu]; omega
    · next hlu =>
      simp only [hp_not, ↓reduceIte]
      rw [upsertLoginWindow_length_none _ _ _ hlu]
      omega
  have ⟨_, heLen⟩ := saveLoginFailure_respects_ceiling s addr email t0 (by omega) heLe
  refine ⟨?_, ?_, ?_, saveLoginFailure_maxPairs s addr email t0,
    by rw [saveLoginFailure_maxEmails]; exact heLen, ?_⟩
  · unfold saveLoginFailure; simp [hne_b, href]
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not]
    rw [hp_ov, he_upd.1]
    simpa using hnoBlind
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not]
    exact hp_len
  · unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not]
    exact he_upd.2

private theorem saveLoginFailureList_email_live (addrs : List (List UInt8)) (s : LoginThrottleState)
    (email : List UInt8) (t0 : Int) (k : Nat)
    (hne : email ≠ []) (href : s.refusalCount = 0) (hnoBlind : s.blindStart = none)
    (hpCap : s.pairTable.length + addrs.length ≤ s.maxPairs) (heLe : s.emailTable.length ≤ s.maxEmails)
    (heSome : lookupLoginWindow s.emailTable (buildEmailKey email) = some { failureCount := k, windowStart := t0 }) :
    let s' := saveLoginFailureList s addrs email t0
    s'.refusalCount = 0 ∧ s'.blindStart = none ∧
    lookupLoginWindow s'.emailTable (buildEmailKey email) = some { failureCount := k + addrs.length, windowStart := t0 } := by
  induction addrs generalizing s k with
  | nil =>
    simp [saveLoginFailureList, href, hnoBlind, heSome]
  | cons a tl ih =>
    simp only [saveLoginFailureList, List.foldl_cons, List.length_cons] at hpCap ⊢
    have hstep := saveLoginFailure_step_email_live s a email t0 k hne href hnoBlind (by omega) heLe heSome
    have ihRes := ih (saveLoginFailure s a email t0) (k + 1) hstep.1 hstep.2.1
      (by have hmp := hstep.2.2.2.1; have hpl := hstep.2.2.1; omega)
      hstep.2.2.2.2.1 hstep.2.2.2.2.2
    rw [show k + 1 + tl.length = k + (tl.length + 1) by omega] at ihRes
    exact ihRes

theorem loginThrottle_fifty_email_failures_survive_clear (s0 : LoginThrottleState)
    (a0 : List UInt8) (rest : List (List UInt8)) (targetAddr email : List UInt8) (t0 now : Int)
    (hne : email ≠ []) (href : s0.refusalCount = 0) (hnoBlind : s0.blindStart = none)
    (h50 : loginThrottleEmailFailureLimit ≤ 1 + rest.length)
    (hpCap : s0.pairTable.length + (1 + rest.length) ≤ s0.maxPairs)
    (heLt : s0.emailTable.length < s0.maxEmails)
    (heNone : lookupLoginWindow s0.emailTable (buildEmailKey email) = none)
    (hwin : now - t0 < loginThrottleWindowNs) :
    let sDone := saveLoginFailureList s0 (a0 :: rest) email t0
    let sCleared := clearLoginFailures sDone targetAddr email
    let (throttled, retry) := checkIfLoginIsThrottled sCleared targetAddr email now
    throttled = true ∧ retry = loginRetryAfterSeconds (now - t0) ∧
    1 ≤ retry ∧ retry ≤ loginThrottleMaxRetryAfter := by
  have hne_b : email.isEmpty = false := by cases email <;> simp_all
  have hp_not : ¬(s0.pairTable.length ≥ s0.maxPairs) := by omega
  have he_not : ¬(s0.emailTable.length ≥ s0.maxEmails) := by omega
  have href_not : ¬(s0.refusalCount > 0) := by omega
  have hcf : countLoginFailureIntoWindow { failureCount := 0, windowStart := t0 } t0 =
      { failureCount := 1, windowStart := t0 } := by
    unfold countLoginFailureIntoWindow loginThrottleWindowNs; simp
  have hp_ov : (updateLoginEntryWithOverflow s0.pairTable (buildLoginPairKey a0 (buildEmailKey email)) t0 s0.maxPairs).2 = false := by
    unfold updateLoginEntryWithOverflow; split <;> simp [hp_not]
  have hp_len1 : (updateLoginEntryWithOverflow s0.pairTable (buildLoginPairKey a0 (buildEmailKey email)) t0 s0.maxPairs).1.length ≤
      s0.pairTable.length + 1 := by
    unfold updateLoginEntryWithOverflow
    split
    · next pw hlu => simp only; rw [upsertLoginWindow_length_found _ _ _ hlu]; omega
    · next hlu => simp only [hp_not, ↓reduceIte]; rw [upsertLoginWindow_length_none _ _ _ hlu]; omega
  have he_ov : (updateLoginEntryWithOverflow s0.emailTable (buildEmailKey email) t0 s0.maxEmails).2 = false := by
    unfold updateLoginEntryWithOverflow; simp [heNone, he_not]
  have ⟨_, heLen1⟩ := saveLoginFailure_respects_ceiling s0 a0 email t0 (by omega) (by omega)
  have heLen1' : (saveLoginFailure s0 a0 email t0).emailTable.length ≤ (saveLoginFailure s0 a0 email t0).maxEmails := by
    rw [saveLoginFailure_maxEmails]; exact heLen1
  have hmp1 := saveLoginFailure_maxPairs s0 a0 email t0
  have hs1_ref : (saveLoginFailure s0 a0 email t0).refusalCount = 0 := by
    unfold saveLoginFailure; simp [hne_b, href]
  have hs1_bl : (saveLoginFailure s0 a0 email t0).blindStart = none := by
    unfold saveLoginFailure; simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not, he_not]
    rw [hp_ov, he_ov]; simpa using hnoBlind
  have hs1_plen : (saveLoginFailure s0 a0 email t0).pairTable.length ≤ s0.pairTable.length + 1 := by
    unfold saveLoginFailure; simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, hp_not]; exact hp_len1
  have hs1_e : lookupLoginWindow (saveLoginFailure s0 a0 email t0).emailTable (buildEmailKey email) =
      some { failureCount := 1, windowStart := t0 } := by
    unfold saveLoginFailure
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, href_not, he_not, updateLoginEntryWithOverflow, heNone]
    rw [hcf, lookup_upsertLoginWindow_self]
  have hlist := saveLoginFailureList_email_live rest (saveLoginFailure s0 a0 email t0) email t0 1
    hne hs1_ref hs1_bl (by omega) heLen1' hs1_e
  dsimp only
  have hs_cl_bl : (clearLoginFailures (saveLoginFailureList s0 (a0 :: rest) email t0) targetAddr email).blindStart = none := by
    unfold clearLoginFailures; simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    exact hlist.2.1
  have hs_cl_p : lookupLoginWindow (clearLoginFailures (saveLoginFailureList s0 (a0 :: rest) email t0) targetAddr email).pairTable
      (buildLoginPairKey targetAddr (buildEmailKey email)) = none := by
    unfold clearLoginFailures; simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    exact lookupLoginWindow_remove_self _ _
  have hs_cl_e : lookupLoginWindow (clearLoginFailures (saveLoginFailureList s0 (a0 :: rest) email t0) targetAddr email).emailTable
      (buildEmailKey email) = some { failureCount := 1 + rest.length, windowStart := t0 } := by
    rw [clearLoginFailures_preserves_email_table]; exact hlist.2.2
  exact checkIfLoginIsThrottled_email_limit_throttles _ targetAddr email
    { failureCount := 1 + rest.length, windowStart := t0 } now hne hs_cl_bl hs_cl_p hs_cl_e h50 hwin

-- ============================================================================
-- 7. Conformance Vectors (curated + bounded exhaustive)
-- ============================================================================

structure AdvanceVec where
  startedAt : Int
  previousCount : Nat
  currentCount : Nat
  now : Int
  expectedStartedAt : Int
  expectedPreviousCount : Nat
  expectedCurrentCount : Nat

def mkAdvanceVec (b : PermitBucket) (now : Int) : AdvanceVec :=
  let out := advanceBucket b now
  { startedAt := b.startedAt
    previousCount := b.previousCount
    currentCount := b.currentCount
    now := now
    expectedStartedAt := out.startedAt
    expectedPreviousCount := out.previousCount
    expectedCurrentCount := out.currentCount }

def advanceVectors : List AdvanceVec :=
  let base : Int := 1000000000000
  let curated := [
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base - 1),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } base,
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 59999999999),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 60000000000),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 60000000001),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 119999999999),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 120000000000),
    mkAdvanceVec { startedAt := base, previousCount := 7, currentCount := 3 } (base + 120000000001),
    mkAdvanceVec { startedAt := base, previousCount := 4294967295, currentCount := 12 } (base + 60000000000),
    mkAdvanceVec { startedAt := base, previousCount := 4294967295, currentCount := 12 } (base + 120000000000)
  ]
  let prevs := [0, 1, 5, 10]
  let currs := [0, 1, 5, 10]
  let deltas : List Int := [-1, 0, 59999999999, 60000000000, 90000000000, 119999999999, 120000000000, 180000000000]
  let grid := prevs.flatMap fun p =>
    currs.flatMap fun c =>
      deltas.map fun d =>
        mkAdvanceVec { startedAt := base, previousCount := p, currentCount := c } (base + d)
  curated ++ grid

structure LoadRetryVec where
  startedAt : Int
  previousCount : Nat
  currentCount : Nat
  now : Int
  permitsPerMinute : Int
  expectedLoadBits : UInt64
  expectedAdmitted : Bool
  expectedRetryAfter : Int
  expectedNextStartedAt : Int
  expectedNextPreviousCount : Nat
  expectedNextCurrentCount : Nat

def mkLoadRetryVec (b : PermitBucket) (now permits : Int) : LoadRetryVec :=
  let load := getBucketLoad b now
  let (nextB, dec) := admitBucket b now permits
  { startedAt := b.startedAt
    previousCount := b.previousCount
    currentCount := b.currentCount
    now := now
    permitsPerMinute := permits
    expectedLoadBits := f64ToBits load
    expectedAdmitted := dec.admitted
    expectedRetryAfter := dec.retryAfterSeconds
    expectedNextStartedAt := nextB.startedAt
    expectedNextPreviousCount := nextB.previousCount
    expectedNextCurrentCount := nextB.currentCount }

def loadRetryVectors : List LoadRetryVec :=
  let base : Int := 1000000000000
  let curated := [
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 1 } base 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 1 } (base + 12000000000) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 0 } (base + 48000000000) 1,
    mkLoadRetryVec { startedAt := base, previousCount := 10, currentCount := 0 } (base + 54000000000) 1,
    mkLoadRetryVec { startedAt := base, previousCount := 10, currentCount := 1 } (base + 54000000000) 2,
    mkLoadRetryVec { startedAt := base, previousCount := 60, currentCount := 0 } (base + 58000000000) 2,
    mkLoadRetryVec { startedAt := base, previousCount := 3, currentCount := 2 } (base + 40000000000) 3,
    mkLoadRetryVec { startedAt := base, previousCount := 100, currentCount := 90 } (base + 6000000000) 100,
    mkLoadRetryVec { startedAt := base, previousCount := 100, currentCount := 90 } (base + 55000000000) 100,
    mkLoadRetryVec { startedAt := base, previousCount := 0, currentCount := 5 } base 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } base 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } (base - 5000000000) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } (base + 60000000000) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } (base + 120000000000) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 1, currentCount := 0 } (base + 59999999999) 1,
    mkLoadRetryVec { startedAt := base, previousCount := 1000000000, currentCount := 0 } (base + 59999999999) 1,
    mkLoadRetryVec { startedAt := base, previousCount := 4294967295, currentCount := 0 } base 2147483647,
    mkLoadRetryVec { startedAt := base, previousCount := 4294967295, currentCount := 0 } (base + 30000000000) 2147483647,
    mkLoadRetryVec { startedAt := base, previousCount := 2, currentCount := 3 } base 5,
    mkLoadRetryVec { startedAt := base, previousCount := 10, currentCount := 0 } (base + 30000000000) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 60, currentCount := 0 } (base + 59000000000) 1,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } (base - 1) 5,
    mkLoadRetryVec { startedAt := base, previousCount := 5, currentCount := 5 } (base - 60000000000) 5
  ]
  let permitsList : List Int := [1, 2, 5, 10]
  let secs : List Int := [-1, 0, 15, 30, 48, 54, 59, 60, 61]
  let grid := permitsList.flatMap fun pm =>
    [0, 1, 5].flatMap fun p =>
      [0, 1, 5].flatMap fun c =>
        secs.map fun s =>
          mkLoadRetryVec { startedAt := base, previousCount := p, currentCount := c } (base + s * 1000000000) pm
  curated ++ grid

structure EvictBucketEntryVec where
  isIPv6 : Bool
  bytes : List UInt8
  startedAt : Int
  previousCount : Nat
  currentCount : Nat
  expectedSurvives : Bool

structure EvictBucketVec where
  now : Int
  entries : List EvictBucketEntryVec
  expectedRemaining : Nat

def mkEvictBucketVec (now : Int) (raw : List (AddressKey × PermitBucket)) : EvictBucketVec :=
  let t : PermitTable := { permitsPerMinute := 10, maxBuckets := 100, entries := raw }
  let out := evictStaleBuckets t now
  { now := now
    entries := raw.map fun (k, b) =>
      { isIPv6 := k.kind == .ipv6
        bytes := k.bytes
        startedAt := b.startedAt
        previousCount := b.previousCount
        currentCount := b.currentCount
        expectedSurvives := !(bucketIsStale b now) }
    expectedRemaining := out.entries.length }

def evictBucketVectors : List EvictBucketVec :=
  let base : Int := 1000000000000
  let k1 : AddressKey := { kind := .ipv4, bytes := [8, 8, 8, 8] ++ List.replicate 12 0 }
  let k2 : AddressKey := { kind := .ipv4, bytes := [1, 1, 1, 1] ++ List.replicate 12 0 }
  let k3 : AddressKey := { kind := .ipv6, bytes := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 1] ++ List.replicate 8 0 }
  let k4 : AddressKey := { kind := .ipv6, bytes := [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 2] ++ List.replicate 8 0 }
  let times : List Int := [0, 60000000000, 119999999999, 120000000000, 120000000001]
  let curated := [
    mkEvictBucketVec base [],
    mkEvictBucketVec (base + 120000000000) [(k1, { startedAt := base, previousCount := 1, currentCount := 2 })],
    mkEvictBucketVec (base + 119999999999) [(k1, { startedAt := base, previousCount := 1, currentCount := 2 })],
    mkEvictBucketVec (base + 120000000000) [
      (k1, { startedAt := base, previousCount := 3, currentCount := 4 }),
      (k2, { startedAt := base + 1, previousCount := 1, currentCount := 1 }),
      (k3, { startedAt := base - 1, previousCount := 0, currentCount := 5 }),
      (k4, { startedAt := base + 60000000000, previousCount := 2, currentCount := 2 })
    ]
  ]
  let grid := times.flatMap fun d1 =>
    times.map fun d2 =>
      mkEvictBucketVec (base + 120000000000) [
        (k1, { startedAt := base + 120000000000 - d1, previousCount := 1, currentCount := 0 }),
        (k2, { startedAt := base + 120000000000 - d2, previousCount := 0, currentCount := 1 }),
        (k3, { startedAt := base + 1, previousCount := 2, currentCount := 2 })
      ]
  curated ++ grid

structure EmailKeyVec where
  email : List UInt8
  expectedKey : List UInt8

def mkEmailKeyVec (bs : List UInt8) : EmailKeyVec :=
  { email := bs, expectedKey := buildEmailKey bs }

def emailKeyVectors : List EmailKeyVec :=
  let rep (n : Nat) (b : UInt8) : List UInt8 := List.replicate n b
  let curated := [
    mkEmailKeyVec (bytesOf ""),
    mkEmailKeyVec (bytesOf "   "),
    mkEmailKeyVec (bytesOf " \t\n\r\x0c\x0b "),
    mkEmailKeyVec (bytesOf "Alice@Example.COM"),
    mkEmailKeyVec (bytesOf "  \tAlice.Bob+Tag@EXAMPLE.COM\r\n "),
    mkEmailKeyVec (rep 319 0x41),
    mkEmailKeyVec (rep 320 0x41),
    mkEmailKeyVec (rep 321 0x41),
    mkEmailKeyVec (rep 500 0x42),
    mkEmailKeyVec (bytesOf "  " ++ rep 320 0x43 ++ bytesOf "\t\n"),
    mkEmailKeyVec (rep 319 0x61 ++ bytesOf " Z"),
    mkEmailKeyVec (rep 319 0x61 ++ bytesOf "Z "),
    mkEmailKeyVec ([0x80, 0x90, 0xff, 0x41, 0x5a, 0x20]),
    mkEmailKeyVec (bytesOf "user|name@Example.org")
  ]
  let alpha : List UInt8 := [0x20, 0x09, 0x41, 0x61, 0x5a, 0x7a, 0x40, 0x2e]
  let len1 := alpha.map fun a => mkEmailKeyVec [a]
  let len2 := alpha.flatMap fun a => alpha.map fun b => mkEmailKeyVec [a, b]
  let len3 := [0x20, 0x41, 0x61, 0x5a].flatMap fun a =>
    [0x20, 0x41, 0x7a, 0x40].flatMap fun b =>
      [0x20, 0x09, 0x41, 0x2e].map fun c => mkEmailKeyVec [a, b, c]
  curated ++ len1 ++ len2 ++ len3

structure PairKeyVec where
  callerAddr : List UInt8
  emailKey : List UInt8
  expectedPairKey : List UInt8

def mkPairKeyVec (addr emailKey : List UInt8) : PairKeyVec :=
  { callerAddr := addr, emailKey := emailKey, expectedPairKey := buildLoginPairKey addr emailKey }

def pairKeyVectors : List PairKeyVec :=
  let addrs : List String := [
    "",
    "not-an-ip",
    "8.8.8.8",
    "  \t8.8.8.8",
    "8.8.8.8 ",
    "010.1.1.1",
    "256.1.1.1",
    "::ffff:8.8.8.8",
    "::FFFF:8.8.8.8",
    "::1",
    "::",
    "2001:db8:1234:5678:aaaa:bbbb:cccc:dddd",
    "2001:DB8:1234:5678:1::1",
    "fe80::1",
    "1:2:3:4:5:6:1.2.3.4",
    "1::2::3"
  ]
  let emails : List String := [
    "",
    "alice@example.com",
    "a|b@example.com",
    "bob+1@test.org"
  ]
  addrs.flatMap fun a => emails.map fun e => mkPairKeyVec (bytesOf a) (bytesOf e)

structure LoginStaleVec where
  failureCount : Nat
  windowStart : Int
  now : Int
  expectedStale : Bool

def loginStaleVectors : List LoginStaleVec :=
  let base : Int := 5000000000000
  let deltas : List Int := [-1, 0, 1, 899999999999, 900000000000, 900000000001, 1800000000000]
  [0, 1, 4, 5, 49, 50].flatMap fun fc =>
    deltas.map fun d =>
      let w : LoginWindow := { failureCount := fc, windowStart := base }
      { failureCount := fc, windowStart := base, now := base + d, expectedStale := checkLoginWindowIsStale w (base + d) }

structure LoginCountVec where
  failureCount : Nat
  windowStart : Int
  now : Int
  expectedFailureCount : Nat
  expectedWindowStart : Int

def loginCountVectors : List LoginCountVec :=
  let base : Int := 5000000000000
  let deltas : List Int := [-1, 0, 450000000000, 899999999999, 900000000000, 900000000001]
  [0, 1, 4, 5, 49, 50, 4294967294].flatMap fun fc =>
    deltas.map fun d =>
      let w : LoginWindow := { failureCount := fc, windowStart := base }
      let out := countLoginFailureIntoWindow w (base + d)
      { failureCount := fc
        windowStart := base
        now := base + d
        expectedFailureCount := out.failureCount
        expectedWindowStart := out.windowStart }

structure LoginEvictEntryVec where
  key : List UInt8
  failureCount : Nat
  windowStart : Int
  expectedSurvives : Bool

structure LoginEvictVec where
  now : Int
  entries : List LoginEvictEntryVec
  expectedRemaining : Nat

def loginEvictVectors : List LoginEvictVec :=
  let base : Int := 5000000000000
  let times : List Int := [0, 450000000000, 899999999999, 900000000000, 900000000001]
  times.flatMap fun d1 =>
    [0, 899999999999, 900000000000].map fun d2 =>
      let raw : List (List UInt8 × LoginWindow) := [
        (bytesOf "k1@example.com", { failureCount := 5, windowStart := base + 900000000000 - d1 }),
        (bytesOf "k2@example.com", { failureCount := 2, windowStart := base + 900000000000 - d2 }),
        (bytesOf "k3@example.com", { failureCount := 1, windowStart := base + 1 })
      ]
      let now := base + 900000000000
      let out := evictStaleLoginWindows raw now
      { now := now
        entries := raw.map fun (k, w) =>
          { key := k, failureCount := w.failureCount, windowStart := w.windowStart,
            expectedSurvives := !(checkLoginWindowIsStale w now) }
        expectedRemaining := out.length }

-- ============================================================================
-- 8. C3 Conformance Test Code Generation (`generated`)
-- ============================================================================

def c3Ulong (n : Nat) : String := toString n ++ "UL"
def c3Ulong64 (n : UInt64) : String := toString n.toNat ++ "UL"
def c3Uint (n : Nat) : String := toString n ++ "U"
def c3Int (i : Int) : String := toString i

def c3ByteArray16 (bs : List UInt8) : String :=
  let padded := (bs ++ List.replicate 16 0).take 16
  "{ " ++ String.intercalate ", " (padded.map fun b => toString b.toNat) ++ " }"

def emitAdvanceVec (v : AdvanceVec) : String :=
  "{ " ++ c3Ulong v.startedAt.toNat ++ ", " ++ c3Uint v.previousCount ++ ", " ++
  c3Uint v.currentCount ++ ", " ++ c3Ulong v.now.toNat ++ ", " ++
  c3Ulong v.expectedStartedAt.toNat ++ ", " ++ c3Uint v.expectedPreviousCount ++ ", " ++
  c3Uint v.expectedCurrentCount ++ " }"

def emitLoadRetryVec (v : LoadRetryVec) : String :=
  "{ " ++ c3Ulong v.startedAt.toNat ++ ", " ++ c3Uint v.previousCount ++ ", " ++
  c3Uint v.currentCount ++ ", " ++ c3Ulong v.now.toNat ++ ", " ++
  c3Int v.permitsPerMinute ++ ", " ++ c3Ulong64 v.expectedLoadBits ++ ", " ++
  c3Bool v.expectedAdmitted ++ ", " ++ c3Long v.expectedRetryAfter ++ ", " ++
  c3Ulong v.expectedNextStartedAt.toNat ++ ", " ++ c3Uint v.expectedNextPreviousCount ++ ", " ++
  c3Uint v.expectedNextCurrentCount ++ " }"

def emitEvictBucketEntry (e : EvictBucketEntryVec) : String :=
  "{ " ++ c3Bool e.isIPv6 ++ ", " ++ c3ByteArray16 e.bytes ++ ", " ++
  c3Ulong e.startedAt.toNat ++ ", " ++ c3Uint e.previousCount ++ ", " ++
  c3Uint e.currentCount ++ ", " ++ c3Bool e.expectedSurvives ++ " }"

def emitEvictBucketArrays (vecs : List EvictBucketVec) : String × String :=
  let rec go (vs : List EvictBucketVec) (offset : Nat)
      (accE : List String) (accV : List String) : List String × List String :=
    match vs with
    | [] => (accE.reverse, accV.reverse)
    | v :: rest =>
      let es := v.entries.map emitEvictBucketEntry
      let vStr := "{ " ++ c3Ulong v.now.toNat ++ ", " ++ toString offset ++ ", " ++
        toString v.entries.length ++ ", " ++ toString v.expectedRemaining ++ " }"
      go rest (offset + v.entries.length) (es.reverse ++ accE) (vStr :: accV)
  let (es, vs) := go vecs 0 [] []
  (String.intercalate ",\n    " es, String.intercalate ",\n    " vs)

def emitEmailVec (v : EmailKeyVec) : String :=
  "{ " ++ c3Bytes v.email ++ ", " ++ c3Bytes v.expectedKey ++ " }"

def emitPairVec (v : PairKeyVec) : String :=
  "{ " ++ c3Bytes v.callerAddr ++ ", " ++ c3Bytes v.emailKey ++ ", " ++ c3Bytes v.expectedPairKey ++ " }"

def emitLoginStaleVec (v : LoginStaleVec) : String :=
  "{ " ++ c3Uint v.failureCount ++ ", " ++ c3Ulong v.windowStart.toNat ++ ", " ++
  c3Ulong v.now.toNat ++ ", " ++ c3Bool v.expectedStale ++ " }"

def emitLoginCountVec (v : LoginCountVec) : String :=
  "{ " ++ c3Uint v.failureCount ++ ", " ++ c3Ulong v.windowStart.toNat ++ ", " ++
  c3Ulong v.now.toNat ++ ", " ++ c3Uint v.expectedFailureCount ++ ", " ++
  c3Ulong v.expectedWindowStart.toNat ++ " }"

def emitLoginEvictEntry (e : LoginEvictEntryVec) : String :=
  "{ " ++ c3Bytes e.key ++ ", " ++ c3Uint e.failureCount ++ ", " ++
  c3Ulong e.windowStart.toNat ++ ", " ++ c3Bool e.expectedSurvives ++ " }"

def emitLoginEvictArrays (vecs : List LoginEvictVec) : String × String :=
  let rec go (vs : List LoginEvictVec) (offset : Nat)
      (accE : List String) (accV : List String) : List String × List String :=
    match vs with
    | [] => (accE.reverse, accV.reverse)
    | v :: rest =>
      let es := v.entries.map emitLoginEvictEntry
      let vStr := "{ " ++ c3Ulong v.now.toNat ++ ", " ++ toString offset ++ ", " ++
        toString v.entries.length ++ ", " ++ toString v.expectedRemaining ++ " }"
      go rest (offset + v.entries.length) (es.reverse ++ accE) (vStr :: accV)
  let (es, vs) := go vecs 0 [] []
  (String.intercalate ",\n    " es, String.intercalate ",\n    " vs)

def generateC3Source : String :=
  let advBody := String.intercalate ",\n    " (advanceVectors.map emitAdvanceVec)
  let lrBody := String.intercalate ",\n    " (loadRetryVectors.map emitLoadRetryVec)
  let (evEntriesBody, evVecsBody) := emitEvictBucketArrays evictBucketVectors
  let emailBody := String.intercalate ",\n    " (emailKeyVectors.map emitEmailVec)
  let pairBody := String.intercalate ",\n    " (pairKeyVectors.map emitPairVec)
  let lsBody := String.intercalate ",\n    " (loginStaleVectors.map emitLoginStaleVec)
  let lcBody := String.intercalate ",\n    " (loginCountVectors.map emitLoginCountVec)
  let (leEntriesBody, leVecsBody) := emitLoginEvictArrays loginEvictVectors
  String.intercalate "\n" [
    "module foundation::http;",
    "",
    "import std::collections::map;",
    "import std::core::mem;",
    "import std::core::string;",
    "import std::time;",
    "import std::time::clock;",
    "",
    "struct LeanRateWindowAdvanceVector",
    "{",
    "    ulong started_at;",
    "    uint previous_count;",
    "    uint current_count;",
    "    ulong now;",
    "    ulong expected_started_at;",
    "    uint expected_previous_count;",
    "    uint expected_current_count;",
    "}",
    "",
    "struct LeanRateWindowLoadRetryVector",
    "{",
    "    ulong started_at;",
    "    uint previous_count;",
    "    uint current_count;",
    "    ulong now;",
    "    int permits_per_minute;",
    "    ulong expected_load_bits;",
    "    bool expected_admitted;",
    "    long expected_retry_after;",
    "    ulong expected_next_started_at;",
    "    uint expected_next_previous_count;",
    "    uint expected_next_current_count;",
    "}",
    "",
    "struct LeanRateWindowEvictEntry",
    "{",
    "    bool is_ipv6;",
    "    char[16] address_bytes;",
    "    ulong started_at;",
    "    uint previous_count;",
    "    uint current_count;",
    "    bool expected_survives;",
    "}",
    "",
    "struct LeanRateWindowEvictVector",
    "{",
    "    ulong now;",
    "    sz entry_start;",
    "    sz entry_count;",
    "    sz expected_remaining_count;",
    "}",
    "",
    "struct LeanRateWindowEmailVector",
    "{",
    "    String email;",
    "    String expected_key;",
    "}",
    "",
    "struct LeanRateWindowPairVector",
    "{",
    "    String caller_address;",
    "    String email_key;",
    "    String expected_pair_key;",
    "}",
    "",
    "struct LeanRateWindowLoginStaleVector",
    "{",
    "    uint failure_count;",
    "    ulong window_start;",
    "    ulong now;",
    "    bool expected_stale;",
    "}",
    "",
    "struct LeanRateWindowLoginCountVector",
    "{",
    "    uint failure_count;",
    "    ulong window_start;",
    "    ulong now;",
    "    uint expected_failure_count;",
    "    ulong expected_window_start;",
    "}",
    "",
    "struct LeanRateWindowLoginEvictEntry",
    "{",
    "    String key;",
    "    uint failure_count;",
    "    ulong window_start;",
    "    bool expected_survives;",
    "}",
    "",
    "struct LeanRateWindowLoginEvictVector",
    "{",
    "    ulong now;",
    "    sz entry_start;",
    "    sz entry_count;",
    "    sz expected_remaining_count;",
    "}",
    "",
    "const LeanRateWindowAdvanceVector[*] LEAN_RATE_WINDOW_ADVANCE_VECTORS = {",
    "    " ++ advBody,
    "};",
    "",
    "const LeanRateWindowLoadRetryVector[*] LEAN_RATE_WINDOW_LOAD_RETRY_VECTORS = {",
    "    " ++ lrBody,
    "};",
    "",
    "const LeanRateWindowEvictEntry[*] LEAN_RATE_WINDOW_EVICT_ENTRIES = {",
    "    " ++ evEntriesBody,
    "};",
    "",
    "const LeanRateWindowEvictVector[*] LEAN_RATE_WINDOW_EVICT_VECTORS = {",
    "    " ++ evVecsBody,
    "};",
    "",
    "const LeanRateWindowEmailVector[*] LEAN_RATE_WINDOW_EMAIL_VECTORS = {",
    "    " ++ emailBody,
    "};",
    "",
    "const LeanRateWindowPairVector[*] LEAN_RATE_WINDOW_PAIR_VECTORS = {",
    "    " ++ pairBody,
    "};",
    "",
    "const LeanRateWindowLoginStaleVector[*] LEAN_RATE_WINDOW_LOGIN_STALE_VECTORS = {",
    "    " ++ lsBody,
    "};",
    "",
    "const LeanRateWindowLoginCountVector[*] LEAN_RATE_WINDOW_LOGIN_COUNT_VECTORS = {",
    "    " ++ lcBody,
    "};",
    "",
    "const LeanRateWindowLoginEvictEntry[*] LEAN_RATE_WINDOW_LOGIN_EVICT_ENTRIES = {",
    "    " ++ leEntriesBody,
    "};",
    "",
    "const LeanRateWindowLoginEvictVector[*] LEAN_RATE_WINDOW_LOGIN_EVICT_VECTORS = {",
    "    " ++ leVecsBody,
    "};",
    "",
    "fn void leanRateWindowAdvanceConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_ADVANCE_VECTORS)",
    "    {",
    "        PermitBucket bucket = { .started_at = (Clock)v.started_at, .previous_count = v.previous_count, .current_count = v.current_count };",
    "        advance_the_bucket(&bucket, (Clock)v.now);",
    "        assert((ulong)bucket.started_at == v.expected_started_at, \"advance started_at mismatch at idx=%d\", (long)idx);",
    "        assert(bucket.previous_count == v.expected_previous_count, \"advance previous_count mismatch at idx=%d\", (long)idx);",
    "        assert(bucket.current_count == v.expected_current_count, \"advance current_count mismatch at idx=%d\", (long)idx);",
    "    }",
    "}",
    "",
    "fn void leanRateWindowLoadAndRetryConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_LOAD_RETRY_VECTORS)",
    "    {",
    "        PermitBucket load_bucket = { .started_at = (Clock)v.started_at, .previous_count = v.previous_count, .current_count = v.current_count };",
    "        double load = get_the_bucket_load(&load_bucket, (Clock)v.now);",
    "        assert(bitcast(load, ulong) == v.expected_load_bits, \"load bits mismatch at idx=%d\", (long)idx);",
    "        PermitBucket bucket = { .started_at = (Clock)v.started_at, .previous_count = v.previous_count, .current_count = v.current_count };",
    "        advance_the_bucket(&bucket, (Clock)v.now);",
    "        bool admitted = true;",
    "        long retry_after = 0;",
    "        if (get_the_bucket_load(&bucket, (Clock)v.now) >= (double)v.permits_per_minute)",
    "        {",
    "            admitted = false;",
    "            retry_after = count_the_retry_after_seconds(&bucket, (Clock)v.now, v.permits_per_minute);",
    "        }",
    "        else",
    "        {",
    "            bucket.current_count++;",
    "        }",
    "        assert(admitted == v.expected_admitted, \"admitted mismatch at idx=%d\", (long)idx);",
    "        assert(retry_after == v.expected_retry_after, \"retry_after mismatch at idx=%d\", (long)idx);",
    "        assert((ulong)bucket.started_at == v.expected_next_started_at, \"next started_at mismatch at idx=%d\", (long)idx);",
    "        assert(bucket.previous_count == v.expected_next_previous_count, \"next previous_count mismatch at idx=%d\", (long)idx);",
    "        assert(bucket.current_count == v.expected_next_current_count, \"next current_count mismatch at idx=%d\", (long)idx);",
    "    }",
    "}",
    "",
    "fn void leanRateWindowEvictBucketsConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_EVICT_VECTORS)",
    "    {",
    "        PermitTable table = { .permits_per_minute = 10, .trust_proxy = false };",
    "        table.bucket_table.init(mem);",
    "        defer table.bucket_table.free();",
    "        foreach (entry : LEAN_RATE_WINDOW_EVICT_ENTRIES[v.entry_start : v.entry_count])",
    "        {",
    "            AddressKey key = { .address_bytes = entry.address_bytes, .kind = AddressKind.IPV4 };",
    "            if (entry.is_ipv6)",
    "            {",
    "                key.kind = AddressKind.IPV6;",
    "            }",
    "            PermitBucket bucket = { .started_at = (Clock)entry.started_at, .previous_count = entry.previous_count, .current_count = entry.current_count };",
    "            table.bucket_table.set(key, bucket);",
    "        }",
    "        evict_the_stale_buckets(&table, (Clock)v.now);",
    "        assert(table.bucket_table.len() == v.expected_remaining_count, \"evict count mismatch at idx=%d\", (long)idx);",
    "        foreach (entry : LEAN_RATE_WINDOW_EVICT_ENTRIES[v.entry_start : v.entry_count])",
    "        {",
    "            AddressKey key = { .address_bytes = entry.address_bytes, .kind = AddressKind.IPV4 };",
    "            if (entry.is_ipv6)",
    "            {",
    "                key.kind = AddressKind.IPV6;",
    "            }",
    "            assert(table.bucket_table.has_key(key) == entry.expected_survives, \"evict key presence mismatch at idx=%d\", (long)idx);",
    "        }",
    "    }",
    "}",
    "",
    "fn void leanRateWindowCeilingBehaviorConformance() @test",
    "{",
    "    RateLimiter* rate_limiter = create_the_rate_limiter(10, false);",
    "    assert(rate_limiter != null, \"ceiling limiter builds at idx=0\");",
    "    PermitTable* permit_table = get_the_permit_table(rate_limiter);",
    "    AddressKey tracked = { .kind = AddressKind.IPV4 };",
    "    tracked.address_bytes[0] = 8;",
    "    tracked.address_bytes[1] = 8;",
    "    tracked.address_bytes[2] = 8;",
    "    tracked.address_bytes[3] = 8;",
    "    PermitDecision tracked_first = admit_the_caller_to_the_table(permit_table, &tracked);",
    "    assert(tracked_first.admitted, \"tracked caller admitted at idx=0\");",
    "    for (int i = 0; i < 99999; i++)",
    "    {",
    "        AddressKey fill_key = { .kind = AddressKind.IPV4 };",
    "        fill_key.address_bytes[0] = 22;",
    "        fill_key.address_bytes[1] = (char)((i >> 16) & 255);",
    "        fill_key.address_bytes[2] = (char)((i >> 8) & 255);",
    "        fill_key.address_bytes[3] = (char)(i & 255);",
    "        PermitDecision fill_dec = admit_the_caller_to_the_table(permit_table, &fill_key);",
    "        assert(fill_dec.admitted, \"fill caller admitted at idx=%d\", (long)i);",
    "    }",
    "    assert(count_the_rate_limiter_buckets_for_the_test(rate_limiter) == RATE_LIMIT_MAXIMUM_BUCKET_COUNT, \"table reached exact ceiling at idx=0\");",
    "    AddressKey newcomer = { .kind = AddressKind.IPV4 };",
    "    newcomer.address_bytes[0] = 9;",
    "    newcomer.address_bytes[1] = 9;",
    "    newcomer.address_bytes[2] = 9;",
    "    newcomer.address_bytes[3] = 9;",
    "    PermitDecision newcomer_dec = admit_the_caller_to_the_table(permit_table, &newcomer);",
    "    assert(!newcomer_dec.admitted, \"newcomer refused at ceiling idx=0\");",
    "    assert(newcomer_dec.retry_after_seconds == (long)(RATE_LIMIT_WINDOW / time::SEC) + 1, \"newcomer retry_after is 61 at ceiling idx=0\");",
    "    PermitDecision tracked_second = admit_the_caller_to_the_table(permit_table, &tracked);",
    "    assert(tracked_second.admitted, \"tracked caller survives ceiling at idx=0\");",
    "    dispose_the_rate_limiter(rate_limiter);",
    "}",
    "",
    "fn void leanRateWindowEmailKeyConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_EMAIL_VECTORS)",
    "    {",
    "        @pool()",
    "        {",
    "            String actual = build_the_email_key(tmem, v.email);",
    "            assert(actual == v.expected_key, \"email key mismatch at idx=%d\", (long)idx);",
    "        };",
    "    }",
    "}",
    "",
    "fn void leanRateWindowPairKeyConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_PAIR_VECTORS)",
    "    {",
    "        @pool()",
    "        {",
    "            String actual = build_the_login_pair_key(tmem, v.caller_address, v.email_key);",
    "            assert(actual == v.expected_pair_key, \"pair key mismatch at idx=%d\", (long)idx);",
    "        };",
    "    }",
    "}",
    "",
    "fn void leanRateWindowLoginStaleConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_LOGIN_STALE_VECTORS)",
    "    {",
    "        LoginWindow w = { .failure_count = v.failure_count, .window_start = (Clock)v.window_start };",
    "        bool actual = check_if_the_login_window_is_stale(&w, (Clock)v.now);",
    "        assert(actual == v.expected_stale, \"login stale mismatch at idx=%d\", (long)idx);",
    "    }",
    "}",
    "",
    "fn void leanRateWindowLoginCountConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_LOGIN_COUNT_VECTORS)",
    "    {",
    "        LoginWindow w = { .failure_count = v.failure_count, .window_start = (Clock)v.window_start };",
    "        count_the_login_failure_into_the_window(&w, (Clock)v.now);",
    "        assert(w.failure_count == v.expected_failure_count, \"login count mismatch at idx=%d\", (long)idx);",
    "        assert((ulong)w.window_start == v.expected_window_start, \"login window_start mismatch at idx=%d\", (long)idx);",
    "    }",
    "}",
    "",
    "fn void leanRateWindowLoginEvictConformance() @test",
    "{",
    "    foreach (idx, v : LEAN_RATE_WINDOW_LOGIN_EVICT_VECTORS)",
    "    {",
    "        map::HashMap{String, LoginWindow} table;",
    "        table.init(mem);",
    "        defer table.free();",
    "        foreach (entry : LEAN_RATE_WINDOW_LOGIN_EVICT_ENTRIES[v.entry_start : v.entry_count])",
    "        {",
    "            LoginWindow w = { .failure_count = entry.failure_count, .window_start = (Clock)entry.window_start };",
    "            table.set(entry.key, w);",
    "        }",
    "        evict_stale_login_windows_from_table(&table, (Clock)v.now);",
    "        assert(table.len() == v.expected_remaining_count, \"login evict count mismatch at idx=%d\", (long)idx);",
    "        foreach (entry : LEAN_RATE_WINDOW_LOGIN_EVICT_ENTRIES[v.entry_start : v.entry_count])",
    "        {",
    "            assert(table.has_key(entry.key) == entry.expected_survives, \"login evict presence mismatch at idx=%d\", (long)idx);",
    "        }",
    "    }",
    "}",
    "",
    "fn void leanRateWindowLoginThrottleThresholdsConformance() @test",
    "{",
    "    clear_the_login_throttle_for_the_test();",
    "    assert(start_the_login_throttle_table(), \"login throttle starts at idx=0\");",
    "    long retry_after = 0;",
    "    NanoDuration login_window_ns = LOGIN_THROTTLE_WINDOW.to_nano();",
    "    assert(!check_if_the_login_is_throttled(\"8.8.8.8\", \"\", &retry_after), \"empty email not throttled at idx=0\");",
    "    assert(retry_after == 0, \"empty email retry_after is 0 at idx=0\");",
    "    Clock t_pair_before = clock::now();",
    "    String[4] first_four_ips = { \"2001:db8:1234:5678::1\", \"2001:db8:1234:5678::2\", \"2001:db8:1234:5678::3\", \"2001:db8:1234:5678::4\" };",
    "    foreach (i, ip : first_four_ips)",
    "    {",
    "        save_the_login_failure(ip, \"  User@Example.COM \");",
    "        assert(!check_if_the_login_is_throttled(\"2001:db8:1234:5678::99\", \"user@example.com\", &retry_after), \"under 5 failures allowed at idx=%d\", (long)i);",
    "    }",
    "    save_the_login_failure(\"2001:db8:1234:5678::5\", \"user@example.com\");",
    "    Clock t_pair_after_save = clock::now();",
    "    Clock t_pair_check_before = clock::now();",
    "    assert(check_if_the_login_is_throttled(\"2001:db8:1234:5678::6\", \"USER@example.com\", &retry_after), \"5th failure across /64 throttles at idx=4\");",
    "    Clock t_pair_check_after = clock::now();",
    "    long pair_min_retry = (login_window_ns - max(t_pair_check_after - t_pair_before, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    long pair_max_retry = (login_window_ns - max(t_pair_check_before - t_pair_after_save, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    assert(retry_after >= pair_min_retry && retry_after <= pair_max_retry, \"pair retry_after matches loginRetryAfterSeconds bracket at idx=4\");",
    "    assert(!check_if_the_login_is_throttled(\"8.8.8.8\", \"user@example.com\", &retry_after), \"different IPv4 spared at idx=5\");",
    "    clear_the_login_failures(\"2001:db8:1234:5678::6\", \"user@example.com\");",
    "    assert(!check_if_the_login_is_throttled(\"2001:db8:1234:5678::6\", \"user@example.com\", &retry_after), \"clear unthrottles /64 pair at idx=6\");",
    "    int[50] email_steps;",
    "    Clock t_email_before = clock::now();",
    "    foreach (idx, step : email_steps)",
    "    {",
    "        @pool()",
    "        {",
    "            long a = (long)(idx / 200) + 11;",
    "            long b = (long)(idx % 200) + 1;",
    "            String distinct_ip = string::format(tmem, \"198.51.%d.%d\", a, b);",
    "            save_the_login_failure(distinct_ip, \"spray@example.com\");",
    "        };",
    "    }",
    "    Clock t_email_after_save = clock::now();",
    "    clear_the_login_failures(\"198.51.11.1\", \"spray@example.com\");",
    "    Clock t_email_check_before = clock::now();",
    "    assert(check_if_the_login_is_throttled(\"198.51.11.1\", \"SPRAY@example.com\", &retry_after), \"50 email failures survive clear_the_login_failures at idx=7\");",
    "    Clock t_email_check_after = clock::now();",
    "    long email_min_retry = (login_window_ns - max(t_email_check_after - t_email_before, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    long email_max_retry = (login_window_ns - max(t_email_check_before - t_email_after_save, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    assert(retry_after >= email_min_retry && retry_after <= email_max_retry, \"email retry_after matches loginRetryAfterSeconds bracket at idx=7\");",
    "    arm_the_login_store_refusal_for_the_test(1);",
    "    Clock t_blind_before = clock::now();",
    "    save_the_login_failure(\"8.8.4.4\", \"victim@example.com\");",
    "    Clock t_blind_after_save = clock::now();",
    "    Clock t_blind_check_before = clock::now();",
    "    assert(check_if_the_login_is_throttled(\"1.1.1.1\", \"other@example.com\", &retry_after), \"blind latch fails closed at idx=8\");",
    "    Clock t_blind_check_after = clock::now();",
    "    long blind_min_retry = (login_window_ns - max(t_blind_check_after - t_blind_before, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    long blind_max_retry = (login_window_ns - max(t_blind_check_before - t_blind_after_save, (NanoDuration)0)).to_ms() / 1000 + 1;",
    "    assert(retry_after >= blind_min_retry && retry_after <= blind_max_retry, \"blind retry_after matches loginRetryAfterSeconds bracket at idx=8\");",
    "    assert(!check_if_the_login_is_throttled(\"1.1.1.1\", \"\", &retry_after), \"empty email bypasses blind latch at idx=9\");",
    "    clear_the_login_throttle_for_the_test();",
    "    dispose_the_login_throttle_table();",
    "}",
    ""
  ]

def generated : List (String × String) :=
  [("lean_ratewindow_conformance_test.c3", generateC3Source)]

end HttpServerSpec.RateWindow
