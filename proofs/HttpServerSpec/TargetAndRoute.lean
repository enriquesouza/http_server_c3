import HttpServerSpec.Emit

namespace HttpServerSpec.TargetAndRoute

open HttpServerSpec.Emit

abbrev Bytes := List UInt8

def maxPathPartCount : Nat := 12
def maxRouteCount : Nat := 192
def maxAllowedMethods : Nat := 8
def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def slashByte : UInt8 := 47
def qmarkByte : UInt8 := 63
def lbraceByte : UInt8 := 123
def rbraceByte : UInt8 := 125
def plusByte : UInt8 := 43
def minusByte : UInt8 := 45

def numberPat : Bytes := [123, 110, 117, 109, 98, 101, 114, 125]
def getBytes : Bytes := [71, 69, 84]
def headBytes : Bytes := [72, 69, 65, 68]

/-! ## 1. Executable Model (byte-for-byte mirror of C3) -/

def isGraphByte (b : UInt8) : Bool :=
  33 ≤ b.toNat && b.toNat ≤ 126

def isDigitByte (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

def trimLeftSlash : Bytes → Bytes
  | [] => []
  | b :: bs => if b == slashByte then trimLeftSlash bs else b :: bs

def splitOnSlashAux (acc : Bytes) : Bytes → List Bytes
  | [] => [acc.reverse]
  | b :: bs =>
      if b == slashByte then acc.reverse :: splitOnSlashAux [] bs
      else splitOnSlashAux (b :: acc) bs

def splitOnSlash (bs : Bytes) : List Bytes :=
  splitOnSlashAux [] bs

def splitPathIntoSegments (path : Bytes) (cap : Nat := maxPathPartCount) : Option (List Bytes) :=
  let trimmed := trimLeftSlash path
  if trimmed.isEmpty then
    some []
  else
    let parts := splitOnSlash trimmed
    if parts.length ≤ cap then some parts else none

def splitQueryAux (acc : Bytes) : Bytes → Bytes × Bytes
  | [] => (acc.reverse, [])
  | b :: bs =>
      if b == qmarkByte then (acc.reverse, bs)
      else splitQueryAux (b :: acc) bs

def splitQuery (target : Bytes) : Bytes × Bytes :=
  splitQueryAux [] target

structure ParsedTarget where
  targetPath : Bytes
  queryString : Bytes
  pathParts : List Bytes
  deriving Repr, DecidableEq

def parseRequestTarget (target : Bytes) : Option ParsedTarget :=
  match target with
  | [] => none
  | b :: _ =>
      if b != slashByte then none
      else if !target.all isGraphByte then none
      else
        let (tp, qs) := splitQuery target
        match splitPathIntoSegments tp maxPathPartCount with
        | none => none
        | some segs => some { targetPath := tp, queryString := qs, pathParts := segs }

def parseDigitsAcc (neg : Bool) (acc : Int) : Bytes → Option Int
  | [] => some acc
  | b :: bs =>
      if isDigitByte b then
        let d : Int := Int.ofNat (b.toNat - 48)
        let next : Int := if neg then acc * 10 - d else acc * 10 + d
        if int64Min ≤ next && next ≤ int64Max then
          parseDigitsAcc neg next bs
        else
          none
      else
        none

def parseWholeNumber (text : Bytes) : Option Int :=
  match text with
  | [] => none
  | b :: bs =>
      if b == minusByte then
        if bs.isEmpty then none else parseDigitsAcc true 0 bs
      else if b == plusByte then
        if bs.isEmpty then none else parseDigitsAcc false 0 bs
      else
        parseDigitsAcc false 0 (b :: bs)

def isBraceParam (seg : Bytes) : Bool :=
  seg.length ≥ 3 && seg.head? == some lbraceByte && seg.getLast? == some rbraceByte

def startsWithBrace (seg : Bytes) : Bool :=
  seg.head? == some lbraceByte

structure RouteRow where
  rowId : Nat
  method : Bytes
  pattern : Bytes
  patternSegments : List Bytes
  literalCount : Nat
  rateLimiterId : Nat
  deriving Repr, DecidableEq

def registerRoute (router : List RouteRow) (rowId : Nat) (method pattern : Bytes)
    (rateLimiterId : Nat := 0) : Option (List RouteRow) :=
  if router.length ≥ maxRouteCount then none
  else
    match splitPathIntoSegments pattern maxPathPartCount with
    | none => none
    | some segs =>
        let lit := (segs.filter (fun s => !isBraceParam s)).length
        let row : RouteRow :=
          { rowId := rowId
          , method := method
          , pattern := pattern
          , patternSegments := segs
          , literalCount := lit
          , rateLimiterId := rateLimiterId }
        some (router ++ [row])

inductive RouteMatchKind where
  | FOUND
  | METHOD_NOT_ALLOWED
  | NOT_FOUND
  deriving Repr, DecidableEq

structure MatchSlots where
  pathNumber : Option Int := none
  failureParamIdx : Option Nat := none
  failureSegment : Option Bytes := none
  deriving Repr, DecidableEq

structure RouteValue where
  name : Bytes
  value : Bytes
  deriving Repr, DecidableEq

structure RouteResult where
  kind : RouteMatchKind
  chosenRow : Option RouteRow
  slots : MatchSlots
  allowedMethods : List Bytes
  rateLimiterId : Nat
  routeValues : List RouteValue
  deriving Repr, DecidableEq

def checkSegmentMatches (patSeg pathSeg : Bytes) (slots : MatchSlots) (paramIdx : Nat) :
    Option MatchSlots :=
  if pathSeg.isEmpty then
    none
  else if patSeg == numberPat then
    match parseWholeNumber pathSeg with
    | some n => some { slots with pathNumber := some n }
    | none =>
        if slots.failureSegment.isNone then
          some { slots with
            failureParamIdx := some paramIdx
            failureSegment := some pathSeg }
        else
          some slots
  else if isBraceParam patSeg then
    some slots
  else if patSeg == pathSeg then
    some slots
  else
    none

def checkPatternMatchesAux :
    List Bytes → List Bytes → MatchSlots → Nat → Option MatchSlots
  | [], [], slots, _ => some slots
  | patSeg :: patRest, pathSeg :: pathRest, slots, paramIdx =>
      match checkSegmentMatches patSeg pathSeg slots paramIdx with
      | none => none
      | some slots' =>
          let nextParamIdx := if isBraceParam patSeg then paramIdx + 1 else paramIdx
          checkPatternMatchesAux patRest pathRest slots' nextParamIdx
  | _, _, _, _ => none

def checkPatternMatches (row : RouteRow) (reqSegs : List Bytes) : Option MatchSlots :=
  if row.patternSegments.length != reqSegs.length then none
  else checkPatternMatchesAux row.patternSegments reqSegs {} 0

def methodMatches (routeMethod reqMethod : Bytes) : Bool :=
  routeMethod == reqMethod || (reqMethod == headBytes && routeMethod == getBytes)

def addAllowedMethod (ms : List Bytes) (m : Bytes) : List Bytes :=
  if ms.contains m then ms
  else if ms.length ≥ maxAllowedMethods then ms
  else ms ++ [m]

def fillRouteValuesAux : List Bytes → List Bytes → List RouteValue
  | patSeg :: patRest, pathSeg :: pathRest =>
      let rest := fillRouteValuesAux patRest pathRest
      if patSeg.length ≥ 3 && patSeg.head? == some lbraceByte && patSeg.getLast? == some rbraceByte then
        { name := (patSeg.drop 1).dropLast, value := pathSeg } :: rest
      else
        rest
  | _, _ => []

def fillRouteValues (patSegs reqSegs : List Bytes) : List RouteValue :=
  fillRouteValuesAux patSegs reqSegs

structure SearchState where
  mostLiteral : Int := -1
  didMatch : Bool := false
  chosenRow : Option RouteRow := none
  outSlots : MatchSlots := {}
  allowedMethods : List Bytes := []
  outRateLimiter : Nat := 0
  deriving Repr, DecidableEq

def stepRouteRow (reqMethod : Bytes) (reqSegs : List Bytes) (row : RouteRow)
    (st : SearchState) : SearchState :=
  match checkPatternMatches row reqSegs with
  | none => st
  | some candSlots =>
      if (row.literalCount : Int) < st.mostLiteral then st
      else
        let stBase : SearchState :=
          if (row.literalCount : Int) > st.mostLiteral then
            { mostLiteral := (row.literalCount : Int)
            , didMatch := true
            , chosenRow := none
            , outSlots := candSlots
            , allowedMethods := []
            , outRateLimiter := 0 }
          else
            { st with didMatch := true }
        let am := addAllowedMethod stBase.allowedMethods row.method
        let rl := if stBase.outRateLimiter == 0 then row.rateLimiterId else stBase.outRateLimiter
        let (ch, outSl) :=
          if stBase.chosenRow.isNone && methodMatches row.method reqMethod then
            (some row, candSlots)
          else
            (stBase.chosenRow, stBase.outSlots)
        { stBase with allowedMethods := am, outRateLimiter := rl, chosenRow := ch, outSlots := outSl }

def findRouteAux (reqMethod : Bytes) (reqSegs : List Bytes) :
    List RouteRow → SearchState → SearchState
  | [], st => st
  | row :: rest, st => findRouteAux reqMethod reqSegs rest (stepRouteRow reqMethod reqSegs row st)

def findRoute (router : List RouteRow) (reqMethod : Bytes) (reqSegs : List Bytes) : RouteResult :=
  let st := findRouteAux reqMethod reqSegs router {}
  if !st.didMatch then
    { kind := .NOT_FOUND
    , chosenRow := none
    , slots := st.outSlots
    , allowedMethods := []
    , rateLimiterId := 0
    , routeValues := [] }
  else
    match st.chosenRow with
    | none =>
        { kind := .METHOD_NOT_ALLOWED
        , chosenRow := none
        , slots := st.outSlots
        , allowedMethods := st.allowedMethods
        , rateLimiterId := st.outRateLimiter
        , routeValues := [] }
    | some chosen =>
        { kind := .FOUND
        , chosenRow := some chosen
        , slots := st.outSlots
        , allowedMethods := []
        , rateLimiterId := chosen.rateLimiterId
        , routeValues := fillRouteValues chosen.patternSegments reqSegs }

/-! ## 2. Declarative Specifications (loop-independent) -/

def joinWithSlash : List Bytes → Bytes
  | [] => []
  | [s] => s
  | s :: rest => s ++ [slashByte] ++ joinWithSlash rest

def SplitPathSpec (path : Bytes) (cap : Nat) (segs : List Bytes) : Prop :=
  segs.length ≤ cap ∧
  (∀ s ∈ segs, slashByte ∉ s) ∧
  (segs = [] ∨ joinWithSlash segs ≠ []) ∧
  ∃ pfx : Bytes,
    (∀ b ∈ pfx, b = slashByte) ∧
    pfx ++ joinWithSlash segs = path ∧
    (∀ rest, joinWithSlash segs = slashByte :: rest → False)

def IsHttpOriginByte (b : UInt8) : Prop :=
  33 ≤ b.toNat ∧ b.toNat ≤ 126

def ValidOriginTargetSpec (target : Bytes) : Prop :=
  (∃ rest, target = slashByte :: rest) ∧
  (∀ b ∈ target, IsHttpOriginByte b) ∧
  ∃ tp qs : Bytes,
    (target = tp ++ [qmarkByte] ++ qs ∨ (target = tp ∧ qs = [])) ∧
    qmarkByte ∉ tp ∧
    ∃ segs, SplitPathSpec tp maxPathPartCount segs

def evalDigits (neg : Bool) (acc : Int) : Bytes → Int
  | [] => acc
  | b :: bs =>
      let d : Int := Int.ofNat (b.toNat - 48)
      let next := if neg then acc * 10 - d else acc * 10 + d
      evalDigits neg next bs

def IsDigitByteProp (b : UInt8) : Prop :=
  48 ≤ b.toNat ∧ b.toNat ≤ 57

def WholeNumberSpec (text : Bytes) (n : Int) : Prop :=
  int64Min ≤ n ∧ n ≤ int64Max ∧
  ∃ (neg : Bool) (ds : Bytes),
    ds ≠ [] ∧
    (∀ b ∈ ds, IsDigitByteProp b) ∧
    evalDigits neg 0 ds = n ∧
    ((neg = false ∧ (text = ds ∨ text = plusByte :: ds)) ∨
     (neg = true ∧ text = minusByte :: ds))

def SegmentMatchesSpec (patSeg pathSeg : Bytes) : Prop :=
  pathSeg ≠ [] ∧
  if patSeg = numberPat then True
  else if isBraceParam patSeg = true then True
  else patSeg = pathSeg

def PatternMatchesSpec (row : RouteRow) (reqSegs : List Bytes) : Prop :=
  ∃ hlen : row.patternSegments.length = reqSegs.length,
    ∀ i : Nat, (h : i < reqSegs.length) →
      SegmentMatchesSpec (row.patternSegments[i]'(hlen ▸ h)) (reqSegs[i]'h)

def MethodMatchesSpec (routeMethod reqMethod : Bytes) : Prop :=
  routeMethod = reqMethod ∨ (reqMethod = headBytes ∧ routeMethod = getBytes)

def HasMatchingRow (router : List RouteRow) (reqSegs : List Bytes) : Prop :=
  ∃ r ∈ router, PatternMatchesSpec r reqSegs

def IsMaxLiteralForPath (router : List RouteRow) (reqSegs : List Bytes) (m : Nat) : Prop :=
  (∃ r ∈ router, PatternMatchesSpec r reqSegs ∧ r.literalCount = m) ∧
  (∀ r ∈ router, PatternMatchesSpec r reqSegs → r.literalCount ≤ m)

/-! ## 3. Theorems -/

/-! ### 3A. Path Splitting Theorems -/

private theorem trimLeftSlash_spec (path : Bytes) :
    ∃ pfx : Bytes,
      (∀ b ∈ pfx, b = slashByte) ∧
      pfx ++ trimLeftSlash path = path ∧
      (∀ rest, trimLeftSlash path = slashByte :: rest → False) := by
  induction path with
  | nil =>
      refine ⟨[], ?_, ?_, ?_⟩
      · intro b hb; cases hb
      · rfl
      · intro rest h; cases h
  | cons b bs ih =>
      by_cases hb : b = slashByte
      · subst hb
        rcases ih with ⟨pfx, hpfx, hcat, hhead⟩
        refine ⟨slashByte :: pfx, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact hpfx x hx
        · simp [trimLeftSlash, hcat]
        · simpa [trimLeftSlash] using hhead
      · refine ⟨[], ?_, ?_, ?_⟩
        · intro x hx; cases hx
        · simp [trimLeftSlash, hb]
        · intro rest h
          simp [trimLeftSlash, hb] at h

private theorem splitOnSlashAux_ne_nil (acc bs : Bytes) :
    splitOnSlashAux acc bs ≠ [] := by
  induction bs generalizing acc with
  | nil => simp [splitOnSlashAux]
  | cons b rest ih =>
      by_cases hb : b == slashByte
      · simp [splitOnSlashAux, hb]
      · simp [splitOnSlashAux, hb, ih]

private theorem joinWithSlash_cons (x : Bytes) (xs : List Bytes) (hxs : xs ≠ []) :
    joinWithSlash (x :: xs) = x ++ [slashByte] ++ joinWithSlash xs := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons y ys => rfl

private theorem splitOnSlashAux_props (acc bs : Bytes) (hacc : slashByte ∉ acc) :
    (∀ s ∈ splitOnSlashAux acc bs, slashByte ∉ s) ∧
    joinWithSlash (splitOnSlashAux acc bs) = acc.reverse ++ bs := by
  induction bs generalizing acc with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro s hs
        simp [splitOnSlashAux] at hs
        subst hs
        simpa [List.mem_reverse] using hacc
      · simp [splitOnSlashAux, joinWithSlash]
  | cons b rest ih =>
      by_cases hb : b == slashByte
      · have hb' : b = slashByte := eq_of_beq hb
        subst hb'
        have ih0 := ih [] (by simp)
        refine ⟨?_, ?_⟩
        · intro s hs
          simp [splitOnSlashAux] at hs
          rcases hs with rfl | hs
          · simpa [List.mem_reverse] using hacc
          · exact ih0.1 s hs
        · simp [splitOnSlashAux]
          rw [joinWithSlash_cons _ _ (splitOnSlashAux_ne_nil [] rest)]
          rw [ih0.2]
          simp
      · have hb' : b ≠ slashByte := by intro h; subst h; simp at hb
        have hacc' : slashByte ∉ b :: acc := by
          intro h
          rcases List.mem_cons.mp h with h1 | h2
          · exact hb' h1.symm
          · exact hacc h2
        have ih1 := ih (b :: acc) hacc'
        refine ⟨?_, ?_⟩
        · intro s hs
          simp [splitOnSlashAux, hb] at hs
          exact ih1.1 s hs
        · simp [splitOnSlashAux, hb]
          rw [ih1.2]
          simp [List.append_assoc]

private theorem all_slash_append_eq {pfx₁ pfx₂ t₁ t₂ : Bytes}
    (hp₁ : ∀ b ∈ pfx₁, b = slashByte)
    (hp₂ : ∀ b ∈ pfx₂, b = slashByte)
    (ht₁ : ∀ rest, t₁ = slashByte :: rest → False)
    (ht₂ : ∀ rest, t₂ = slashByte :: rest → False)
    (heq : pfx₁ ++ t₁ = pfx₂ ++ t₂) : pfx₁ = pfx₂ ∧ t₁ = t₂ := by
  induction pfx₁ generalizing pfx₂ with
  | nil =>
      cases pfx₂ with
      | nil => exact ⟨rfl, by simpa using heq⟩
      | cons b₂ bs₂ =>
          have hb₂ : b₂ = slashByte := hp₂ b₂ (by simp)
          subst hb₂
          simp at heq
          exact False.elim (ht₁ (bs₂ ++ t₂) heq)
  | cons b₁ bs₁ ih =>
      have hb₁ : b₁ = slashByte := hp₁ b₁ (by simp)
      subst hb₁
      cases pfx₂ with
      | nil =>
          simp at heq
          exact False.elim (ht₂ (bs₁ ++ t₁) heq.symm)
      | cons b₂ bs₂ =>
          have hb₂ : b₂ = slashByte := hp₂ b₂ (by simp)
          subst hb₂
          simp at heq
          have ⟨hbs, ht⟩ := ih (fun b hb => hp₁ b (by simp [hb])) (fun b hb => hp₂ b (by simp [hb])) heq
          exact ⟨congrArg (slashByte :: ·) hbs, ht⟩

private theorem split_slash_free_prefix {x₁ x₂ t₁ t₂ : Bytes}
    (hx₁ : slashByte ∉ x₁) (hx₂ : slashByte ∉ x₂)
    (heq : x₁ ++ [slashByte] ++ t₁ = x₂ ++ [slashByte] ++ t₂) :
    x₁ = x₂ ∧ t₁ = t₂ := by
  induction x₁ generalizing x₂ with
  | nil =>
      cases x₂ with
      | nil => simpa using heq
      | cons b₂ bs₂ =>
          simp [List.append_assoc] at heq
          have : b₂ = slashByte := heq.1.symm
          subst this
          exact False.elim (hx₂ (by simp))
  | cons b₁ bs₁ ih =>
      cases x₂ with
      | nil =>
          simp [List.append_assoc] at heq
          have : b₁ = slashByte := heq.1
          subst this
          exact False.elim (hx₁ (by simp))
      | cons b₂ bs₂ =>
          simp [List.append_assoc] at heq
          rcases heq with ⟨rfl, htail⟩
          have htail' : bs₁ ++ [slashByte] ++ t₁ = bs₂ ++ [slashByte] ++ t₂ := by
            simpa [List.append_assoc] using htail
          have ⟨hbs, ht⟩ := ih (fun h => hx₁ (by simp [h])) (fun h => hx₂ (by simp [h])) htail'
          exact ⟨congrArg (b₁ :: ·) hbs, ht⟩

private theorem joinWithSlash_inj_nonempty {segs₁ segs₂ : List Bytes}
    (hs₁ : segs₁ ≠ []) (hs₂ : segs₂ ≠ [])
    (h₁ : ∀ s ∈ segs₁, slashByte ∉ s)
    (h₂ : ∀ s ∈ segs₂, slashByte ∉ s)
    (heq : joinWithSlash segs₁ = joinWithSlash segs₂) : segs₁ = segs₂ := by
  induction segs₁ generalizing segs₂ with
  | nil => exact absurd rfl hs₁
  | cons x xs ih =>
      cases segs₂ with
      | nil => exact absurd rfl hs₂
      | cons y ys =>
          cases xs with
          | nil =>
              cases ys with
              | nil => simpa [joinWithSlash] using heq
              | cons z zs =>
                  rw [joinWithSlash_cons y (z :: zs) (by simp)] at heq
                  simp [joinWithSlash] at heq
                  have hmem : slashByte ∈ x := by rw [heq]; simp
                  exact False.elim ((h₁ x (by simp)) hmem)
          | cons u us =>
              cases ys with
              | nil =>
                  rw [joinWithSlash_cons x (u :: us) (by simp)] at heq
                  simp [joinWithSlash] at heq
                  have hmem : slashByte ∈ y := by rw [← heq]; simp
                  exact False.elim ((h₂ y (by simp)) hmem)
              | cons z zs =>
                  rw [joinWithSlash_cons x (u :: us) (by simp)] at heq
                  rw [joinWithSlash_cons y (z :: zs) (by simp)] at heq
                  have ⟨hxy, htail⟩ := split_slash_free_prefix
                    (h₁ x (by simp)) (h₂ y (by simp)) heq
                  subst hxy
                  have hxs := ih (by simp) (by simp)
                    (fun s hs => h₁ s (by simp [hs]))
                    (fun s hs => h₂ s (by simp [hs]))
                    htail
                  exact congrArg (x :: ·) hxs

private theorem joinWithSlash_inj {segs₁ segs₂ : List Bytes}
    (h₁ : ∀ s ∈ segs₁, slashByte ∉ s)
    (h₂ : ∀ s ∈ segs₂, slashByte ∉ s)
    (hne₁ : segs₁ = [] ∨ joinWithSlash segs₁ ≠ [])
    (hne₂ : segs₂ = [] ∨ joinWithSlash segs₂ ≠ [])
    (heq : joinWithSlash segs₁ = joinWithSlash segs₂) : segs₁ = segs₂ := by
  cases segs₁ with
  | nil =>
      cases segs₂ with
      | nil => rfl
      | cons y ys =>
          rcases hne₂ with h | h
          · cases h
          · simp [joinWithSlash] at heq
            exact False.elim (h heq)
  | cons x xs =>
      cases segs₂ with
      | nil =>
          rcases hne₁ with h | h
          · cases h
          · simp [joinWithSlash] at heq
            exact False.elim (h heq)
      | cons y ys =>
          exact joinWithSlash_inj_nonempty (by simp) (by simp) h₁ h₂ heq

theorem splitPathIntoSegments_spec_sound (path : Bytes) (cap : Nat) (segs : List Bytes)
    (h : splitPathIntoSegments path cap = some segs) :
    SplitPathSpec path cap segs := by
  unfold splitPathIntoSegments at h
  have ⟨pfx, hpfx, hcat, hhead⟩ := trimLeftSlash_spec path
  by_cases hempty : (trimLeftSlash path).isEmpty
  · simp [hempty] at h
    subst h
    refine ⟨Nat.zero_le cap, ?_, Or.inl rfl, pfx, hpfx, ?_, ?_⟩
    · intro s hs; cases hs
    · have ht : trimLeftSlash path = [] := List.isEmpty_iff.mp hempty
      simpa [joinWithSlash, ht] using hcat
    · intro rest hr; cases hr
  · simp [hempty] at h
    rcases h with ⟨hlen, hsegs⟩
    subst hsegs
    have props := splitOnSlashAux_props [] (trimLeftSlash path) (by simp)
    have hne : joinWithSlash (splitOnSlash (trimLeftSlash path)) ≠ [] := by
      rw [show splitOnSlash (trimLeftSlash path) = splitOnSlashAux [] (trimLeftSlash path) from rfl]
      rw [props.2]
      intro h0
      simp at h0
      simp [h0] at hempty
    refine ⟨hlen, props.1, Or.inr hne, pfx, hpfx, ?_, ?_⟩
    · rw [show splitOnSlash (trimLeftSlash path) = splitOnSlashAux [] (trimLeftSlash path) from rfl]
      rw [props.2]
      simpa using hcat
    · rw [show splitOnSlash (trimLeftSlash path) = splitOnSlashAux [] (trimLeftSlash path) from rfl]
      rw [props.2]
      simpa using hhead

theorem splitPathIntoSegments_unique (path : Bytes) (cap₁ cap₂ : Nat) (segs₁ segs₂ : List Bytes)
    (hs₁ : SplitPathSpec path cap₁ segs₁) (hs₂ : SplitPathSpec path cap₂ segs₂) :
    segs₁ = segs₂ := by
  rcases hs₁ with ⟨_, hsf₁, hne₁, pfx₁, hp₁, hcat₁, hhead₁⟩
  rcases hs₂ with ⟨_, hsf₂, hne₂, pfx₂, hp₂, hcat₂, hhead₂⟩
  have ⟨_, hj⟩ := all_slash_append_eq hp₁ hp₂ hhead₁ hhead₂ (hcat₁.trans hcat₂.symm)
  exact joinWithSlash_inj hsf₁ hsf₂ hne₁ hne₂ hj

theorem splitPathIntoSegments_spec_complete (path : Bytes) (cap : Nat) (segs : List Bytes)
    (hspec : SplitPathSpec path cap segs) :
    splitPathIntoSegments path cap = some segs := by
  have hspec' := hspec
  rcases hspec with ⟨hlen, _, hne, pfx, hp, hcat, hhead⟩
  have ⟨pfx₀, hp₀, hcat₀, hhead₀⟩ := trimLeftSlash_spec path
  have ⟨_, htrim⟩ := all_slash_append_eq hp hp₀ hhead hhead₀ (hcat.trans hcat₀.symm)
  unfold splitPathIntoSegments
  by_cases hempty : (trimLeftSlash path).isEmpty
  · have ht0 : trimLeftSlash path = [] := List.isEmpty_iff.mp hempty
    rw [ht0] at htrim
    rcases hne with rfl | hne'
    · simp [hempty]
    · exact absurd htrim hne'
  · have hparts := splitPathIntoSegments_spec_sound path (splitOnSlash (trimLeftSlash path)).length
      (splitOnSlash (trimLeftSlash path)) (by simp [splitPathIntoSegments, hempty])
    have heq : splitOnSlash (trimLeftSlash path) = segs :=
      splitPathIntoSegments_unique path (splitOnSlash (trimLeftSlash path)).length cap _ segs hparts hspec'
    simp [hempty, heq, hlen]

theorem splitPathIntoSegments_bounds (path : Bytes) (cap : Nat) (segs : List Bytes)
    (h : splitPathIntoSegments path cap = some segs) :
    segs.length ≤ cap :=
  (splitPathIntoSegments_spec_sound path cap segs h).1

theorem splitPathIntoSegments_never_truncates (path : Bytes) (cap₁ cap₂ : Nat) (segs : List Bytes)
    (h : splitPathIntoSegments path cap₁ = some segs) (hcap : cap₁ ≤ cap₂) :
    splitPathIntoSegments path cap₂ = some segs := by
  have hspec := splitPathIntoSegments_spec_sound path cap₁ segs h
  exact splitPathIntoSegments_spec_complete path cap₂ segs
    ⟨Nat.le_trans hspec.1 hcap, hspec.2⟩

theorem splitPathIntoSegments_rejects_over_ceiling (path : Bytes) (cap : Nat)
    (hne : trimLeftSlash path ≠ [])
    (hover : (splitOnSlash (trimLeftSlash path)).length > cap) :
    splitPathIntoSegments path cap = none := by
  have hempty : (trimLeftSlash path).isEmpty = false := by
    cases h : trimLeftSlash path with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp [splitPathIntoSegments, hempty]
  omega

/-! ### 3B. Request Target Parsing Theorems -/

private theorem splitQueryAux_spec (acc target : Bytes) (hacc : qmarkByte ∉ acc) :
    qmarkByte ∉ (splitQueryAux acc target).1 ∧
    ((target = [] ∧ (splitQueryAux acc target).1 = acc.reverse ∧ (splitQueryAux acc target).2 = []) ∨
     (qmarkByte ∉ target ∧ (splitQueryAux acc target).1 = acc.reverse ++ target ∧ (splitQueryAux acc target).2 = []) ∨
     (acc.reverse ++ target = (splitQueryAux acc target).1 ++ [qmarkByte] ++ (splitQueryAux acc target).2)) := by
  induction target generalizing acc with
  | nil =>
      simp only [splitQueryAux]
      refine ⟨by simpa [List.mem_reverse] using hacc, Or.inl (by simp)⟩
  | cons b rest ih =>
      by_cases hb : b == qmarkByte
      · have hb' : b = qmarkByte := eq_of_beq hb
        subst hb'
        simp only [splitQueryAux, hb, ↓reduceIte]
        refine ⟨by simpa [List.mem_reverse] using hacc, Or.inr (Or.inr (by simp))⟩
      · have hb' : b ≠ qmarkByte := by intro h; subst h; simp at hb
        have hacc' : qmarkByte ∉ b :: acc := by
          intro h
          rcases List.mem_cons.mp h with h1 | h2
          · exact hb' h1.symm
          · exact hacc h2
        have ih1 := ih (b :: acc) hacc'
        simp only [splitQueryAux, hb, Bool.false_eq_true, ↓reduceIte]
        rcases ih1 with ⟨htp, hdisj⟩
        refine ⟨htp, ?_⟩
        rcases hdisj with ⟨rfl, h1, h2⟩ | ⟨hnot, h1, h2⟩ | hcat
        · exact Or.inr (Or.inl ⟨by simp [hb'.symm], by simpa using h1, h2⟩)
        · exact Or.inr (Or.inl ⟨by intro h; rcases List.mem_cons.mp h with h' | h'; exact hb' h'.symm; exact hnot h', by simpa [List.append_assoc] using h1, h2⟩)
        · exact Or.inr (Or.inr (by simpa [List.append_assoc] using hcat))

private theorem splitQuery_spec (target : Bytes) :
    qmarkByte ∉ (splitQuery target).1 ∧
    (target = (splitQuery target).1 ++ [qmarkByte] ++ (splitQuery target).2 ∨
      (target = (splitQuery target).1 ∧ (splitQuery target).2 = [])) := by
  have h := splitQueryAux_spec [] target (by simp)
  rcases h with ⟨htp, hdisj⟩
  dsimp only [splitQuery]
  refine ⟨htp, ?_⟩
  rcases hdisj with ⟨rfl, h1, h2⟩ | ⟨_, h1, h2⟩ | hcat
  · exact Or.inr ⟨by simpa using h1.symm, h2⟩
  · exact Or.inr ⟨by simpa using h1.symm, h2⟩
  · exact Or.inl (by simpa using hcat)

private theorem splitQuery_unique {tp₁ qs₁ tp₂ qs₂ target : Bytes}
    (hq₁ : qmarkByte ∉ tp₁) (hq₂ : qmarkByte ∉ tp₂)
    (h₁ : target = tp₁ ++ [qmarkByte] ++ qs₁ ∨ (target = tp₁ ∧ qs₁ = []))
    (h₂ : target = tp₂ ++ [qmarkByte] ++ qs₂ ∨ (target = tp₂ ∧ qs₂ = [])) :
    tp₁ = tp₂ ∧ qs₁ = qs₂ := by
  rcases h₁ with h1 | ⟨h1, rfl⟩
  · rcases h₂ with h2 | ⟨h2, rfl⟩
    · have heq : tp₁ ++ [qmarkByte] ++ qs₁ = tp₂ ++ [qmarkByte] ++ qs₂ := h1.symm.trans h2
      clear h1 h2
      induction tp₁ generalizing tp₂ with
      | nil =>
          cases tp₂ with
          | nil => simpa using heq
          | cons b₂ bs₂ =>
              simp [List.append_assoc] at heq
              exact False.elim (hq₂ (by rw [← heq.1]; simp))
      | cons b₁ bs₁ ih =>
          cases tp₂ with
          | nil =>
              simp [List.append_assoc] at heq
              exact False.elim (hq₁ (by rw [heq.1]; simp))
          | cons b₂ bs₂ =>
              simp [List.append_assoc] at heq
              rcases heq with ⟨rfl, htail⟩
              have htail' : bs₁ ++ [qmarkByte] ++ qs₁ = bs₂ ++ [qmarkByte] ++ qs₂ := by
                simpa [List.append_assoc] using htail
              have ⟨hbs, hqs⟩ := ih (fun h => hq₁ (by simp [h])) (fun h => hq₂ (by simp [h])) htail'
              exact ⟨congrArg (b₁ :: ·) hbs, hqs⟩
    · have : qmarkByte ∈ tp₂ := by rw [← h2, h1]; simp
      exact False.elim (hq₂ this)
  · rcases h₂ with h2 | ⟨h2, rfl⟩
    · have : qmarkByte ∈ tp₁ := by rw [← h1, h2]; simp
      exact False.elim (hq₁ this)
    · exact ⟨h1.symm.trans h2, rfl⟩

theorem parseRequestTarget_sound (target : Bytes) (res : ParsedTarget)
    (h : parseRequestTarget target = some res) :
    ValidOriginTargetSpec target ∧
    res.pathParts.length ≤ maxPathPartCount ∧
    qmarkByte ∉ res.targetPath ∧
    (target = res.targetPath ++ [qmarkByte] ++ res.queryString ∨
      (target = res.targetPath ∧ res.queryString = [])) ∧
    SplitPathSpec res.targetPath maxPathPartCount res.pathParts := by
  cases target with
  | nil => simp [parseRequestTarget] at h
  | cons b rest =>
      by_cases hb : b = slashByte
      · subst hb
        by_cases hgraph : (slashByte :: rest).all isGraphByte
        · simp [parseRequestTarget, hgraph] at h
          have hq := splitQuery_spec (slashByte :: rest)
          cases hs : splitPathIntoSegments (splitQuery (slashByte :: rest)).1 maxPathPartCount with
          | none => simp [hs] at h
          | some segs =>
              simp [hs] at h
              subst h
              have hsplit := splitPathIntoSegments_spec_sound _ _ _ hs
              have hbytes : ∀ x ∈ (slashByte :: rest), IsHttpOriginByte x := by
                intro x hx
                have hg := List.all_eq_true.mp hgraph x hx
                simp [isGraphByte] at hg
                exact hg
              refine ⟨⟨⟨rest, rfl⟩, hbytes, _, _, hq.2, hq.1, segs, hsplit⟩, hsplit.1, hq.1, hq.2, hsplit⟩
        · simp [parseRequestTarget, hgraph] at h
      · simp [parseRequestTarget, hb] at h

theorem parseRequestTarget_complete (target : Bytes)
    (hspec : ValidOriginTargetSpec target) :
    ∃ res, parseRequestTarget target = some res := by
  rcases hspec with ⟨⟨rest, rfl⟩, hbytes, tp, qs, hcat, hq, segs, hsplit⟩
  have hq' := splitQuery_spec (slashByte :: rest)
  have ⟨htp, _⟩ := splitQuery_unique hq hq'.1 hcat hq'.2
  have hsplit' := splitPathIntoSegments_spec_complete tp maxPathPartCount segs hsplit
  have hgraph : (slashByte :: rest).all isGraphByte = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have hx' := hbytes x hx
    simp [isGraphByte, IsHttpOriginByte] at hx' ⊢
    exact hx'
  refine ⟨{ targetPath := tp, queryString := (splitQuery (slashByte :: rest)).2, pathParts := segs }, ?_⟩
  simp [parseRequestTarget, hgraph]
  rw [← htp, hsplit']

theorem parseRequestTarget_rejects_attack_classes (target : Bytes) :
    (target = [] → parseRequestTarget target = none) ∧
    ((∀ rest, target ≠ slashByte :: rest) → parseRequestTarget target = none) ∧
    ((∃ b ∈ target, b.toNat < 33 ∨ b.toNat ≥ 127) → parseRequestTarget target = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; rfl
  · intro hno
    cases target with
    | nil => rfl
    | cons b rest =>
        have hb : b ≠ slashByte := fun heq => hno rest (by subst heq; rfl)
        simp [parseRequestTarget, hb]
  · intro ⟨b, hmem, hbad⟩
    cases target with
    | nil => rfl
    | cons b₀ rest =>
        by_cases h0 : b₀ = slashByte
        · subst h0
          have hall : ((slashByte :: rest).all isGraphByte) = false := by
            by_cases hall' : (slashByte :: rest).all isGraphByte = true
            · have hg := List.all_eq_true.mp hall' b hmem
              simp [isGraphByte] at hg
              omega
            · cases h : (slashByte :: rest).all isGraphByte <;> simp_all
          simp [parseRequestTarget, hall]
        · simp [parseRequestTarget, h0]

theorem parseRequestTarget_bounds (target : Bytes) (res : ParsedTarget)
    (h : parseRequestTarget target = some res) :
    res.pathParts.length ≤ 12 ∧ res.targetPath.head? = some slashByte := by
  have hs := parseRequestTarget_sound target res h
  refine ⟨hs.2.1, ?_⟩
  rcases hs.1 with ⟨⟨rest, hrest⟩, _, _⟩
  rcases hs.2.2.2.1 with h1 | ⟨h1, _⟩
  · have hcat : slashByte :: rest = res.targetPath ++ [qmarkByte] ++ res.queryString := hrest ▸ h1
    cases htp : res.targetPath with
    | nil =>
        simp [htp] at hcat
        exact absurd hcat.1 (by decide)
    | cons x xs =>
        simp [htp] at hcat
        simp [hcat.1]
  · rw [← h1, hrest]
    rfl

theorem parseRequestTarget_rejects_over_ceiling (target : Bytes)
    (hne : trimLeftSlash (splitQuery target).1 ≠ [])
    (hover : (splitOnSlash (trimLeftSlash (splitQuery target).1)).length > maxPathPartCount) :
    parseRequestTarget target = none := by
  cases target with
  | nil => rfl
  | cons b rest =>
      by_cases hb : b = slashByte
      · subst hb
        by_cases hg : (slashByte :: rest).all isGraphByte
        · have hs := splitPathIntoSegments_rejects_over_ceiling
            (splitQuery (slashByte :: rest)).1 maxPathPartCount hne hover
          simp [parseRequestTarget, hg, hs]
        · simp [parseRequestTarget, hg]
      · simp [parseRequestTarget, hb]

/-! ### 3C. Whole Number Segment (`{number}`) Theorems -/

private theorem evalDigits_nonneg_mono (acc : Int) (hacc : 0 ≤ acc) (bs : Bytes)
    (hbs : ∀ b ∈ bs, IsDigitByteProp b) :
    acc ≤ evalDigits false acc bs := by
  induction bs generalizing acc with
  | nil => simp [evalDigits]
  | cons b rest ih =>
      have hb := hbs b (by simp)
      have hc : (0 : Int) ≤ Int.ofNat (b.toNat - 48) := Int.natCast_nonneg _
      have hnext : acc ≤ acc * 10 + Int.ofNat (b.toNat - 48) := by omega
      have hih := ih (acc * 10 + Int.ofNat (b.toNat - 48)) (by omega) (fun x hx => hbs x (by simp [hx]))
      simpa [evalDigits] using Int.le_trans hnext hih

private theorem evalDigits_neg_mono (acc : Int) (hacc : acc ≤ 0) (bs : Bytes)
    (hbs : ∀ b ∈ bs, IsDigitByteProp b) :
    evalDigits true acc bs ≤ acc := by
  induction bs generalizing acc with
  | nil => simp [evalDigits]
  | cons b rest ih =>
      have hb := hbs b (by simp)
      have hc : (0 : Int) ≤ Int.ofNat (b.toNat - 48) := Int.natCast_nonneg _
      have hnext : acc * 10 - Int.ofNat (b.toNat - 48) ≤ acc := by omega
      have hih := ih (acc * 10 - Int.ofNat (b.toNat - 48)) (by omega) (fun x hx => hbs x (by simp [hx]))
      simpa [evalDigits] using Int.le_trans hih hnext

private theorem parseDigitsAcc_nonneg (acc : Int) (hacc0 : 0 ≤ acc) (haccMax : acc ≤ int64Max)
    (bs : Bytes) (v : Int) :
    parseDigitsAcc false acc bs = some v ↔
      (∀ b ∈ bs, IsDigitByteProp b) ∧
      evalDigits false acc bs = v ∧
      int64Min ≤ v ∧ v ≤ int64Max := by
  induction bs generalizing acc with
  | nil =>
      simp [parseDigitsAcc, evalDigits, int64Min]
      intro h; subst h; exact ⟨by omega, haccMax⟩
  | cons b rest ih =>
      by_cases hd : isDigitByte b
      · have hb : IsDigitByteProp b := by simp [isDigitByte, IsDigitByteProp] at hd ⊢; exact hd
        let d : Int := Int.ofNat (b.toNat - 48)
        have hd0 : 0 ≤ d := Int.natCast_nonneg _
        let next : Int := acc * 10 + d
        have hnext0 : 0 ≤ next := by dsimp [next]; omega
        simp only [parseDigitsAcc, hd, Bool.false_eq_true, ↓reduceIte, evalDigits]
        by_cases hrange : int64Min ≤ next ∧ next ≤ int64Max
        · have hcond : (int64Min ≤ next && next ≤ int64Max) = true := by
            simp [hrange]
          simp only [show (decide (int64Min ≤ acc * 10 + Int.ofNat (b.toNat - 48)) &&
            decide (acc * 10 + Int.ofNat (b.toNat - 48) ≤ int64Max)) = true from hcond, ↓reduceIte]
          have hih := ih next hnext0 hrange.2
          change parseDigitsAcc false next rest = some v ↔ _
          rw [hih]
          constructor
          · rintro ⟨hrest, hev, hmin, hmax⟩
            refine ⟨?_, hev, hmin, hmax⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hb
            · exact hrest x hx
          · rintro ⟨hall, hev, hmin, hmax⟩
            exact ⟨fun x hx => hall x (by simp [hx]), hev, hmin, hmax⟩
        · have hmin_next : int64Min ≤ next := by
            have : int64Min ≤ 0 := by decide
            omega
          have hnextGt : next > int64Max := by
            by_cases hle : next ≤ int64Max
            · exact absurd ⟨hmin_next, hle⟩ hrange
            · omega
          have hcond : (int64Min ≤ next && next ≤ int64Max) = false := by
            cases h : (decide (int64Min ≤ next) && decide (next ≤ int64Max))
            · rfl
            · exfalso
              have h' : int64Min ≤ next ∧ next ≤ int64Max := by
                simpa [Bool.and_eq_true, decide_eq_true_eq] using h
              exact hrange h'
          simp only [show (decide (int64Min ≤ acc * 10 + Int.ofNat (b.toNat - 48)) &&
            decide (acc * 10 + Int.ofNat (b.toNat - 48) ≤ int64Max)) = false from hcond,
            Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨hall, hev, _, hmax⟩
            have hmono := evalDigits_nonneg_mono next hnext0 rest (fun x hx => hall x (by simp [hx]))
            have hev' : evalDigits false next rest = v := by simpa [evalDigits, next, d] using hev
            have : next ≤ v := hev' ▸ hmono
            omega
      · have hnb : ¬ IsDigitByteProp b := by simp [isDigitByte, IsDigitByteProp] at hd ⊢; exact hd
        simp [parseDigitsAcc, hd]
        rintro ⟨hb1, hb2⟩ _
        exact False.elim (hnb ⟨hb1, hb2⟩)

private theorem parseDigitsAcc_neg (acc : Int) (hacc0 : acc ≤ 0) (haccMin : int64Min ≤ acc)
    (bs : Bytes) (v : Int) :
    parseDigitsAcc true acc bs = some v ↔
      (∀ b ∈ bs, IsDigitByteProp b) ∧
      evalDigits true acc bs = v ∧
      int64Min ≤ v ∧ v ≤ int64Max := by
  induction bs generalizing acc with
  | nil =>
      simp [parseDigitsAcc, evalDigits, int64Max]
      intro h; subst h; exact ⟨haccMin, by omega⟩
  | cons b rest ih =>
      by_cases hd : isDigitByte b
      · have hb : IsDigitByteProp b := by simp [isDigitByte, IsDigitByteProp] at hd ⊢; exact hd
        let d : Int := Int.ofNat (b.toNat - 48)
        have hd0 : 0 ≤ d := Int.natCast_nonneg _
        let next : Int := acc * 10 - d
        have hnext0 : next ≤ 0 := by dsimp [next]; omega
        simp only [parseDigitsAcc, hd, ↓reduceIte, evalDigits]
        by_cases hrange : int64Min ≤ next ∧ next ≤ int64Max
        · have hcond : (int64Min ≤ next && next ≤ int64Max) = true := by
            simp [hrange]
          simp only [show (decide (int64Min ≤ acc * 10 - Int.ofNat (b.toNat - 48)) &&
            decide (acc * 10 - Int.ofNat (b.toNat - 48) ≤ int64Max)) = true from hcond, ↓reduceIte]
          have hih := ih next hnext0 hrange.1
          change parseDigitsAcc true next rest = some v ↔ _
          rw [hih]
          constructor
          · rintro ⟨hrest, hev, hmin, hmax⟩
            refine ⟨?_, hev, hmin, hmax⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hb
            · exact hrest x hx
          · rintro ⟨hall, hev, hmin, hmax⟩
            exact ⟨fun x hx => hall x (by simp [hx]), hev, hmin, hmax⟩
        · have hmax_next : next ≤ int64Max := by
            have : 0 ≤ int64Max := by decide
            omega
          have hnextLt : next < int64Min := by
            by_cases hge : int64Min ≤ next
            · exact absurd ⟨hge, hmax_next⟩ hrange
            · omega
          have hcond : (int64Min ≤ next && next ≤ int64Max) = false := by
            cases h : (decide (int64Min ≤ next) && decide (next ≤ int64Max))
            · rfl
            · exfalso
              have h' : int64Min ≤ next ∧ next ≤ int64Max := by
                simpa [Bool.and_eq_true, decide_eq_true_eq] using h
              exact hrange h'
          simp only [show (decide (int64Min ≤ acc * 10 - Int.ofNat (b.toNat - 48)) &&
            decide (acc * 10 - Int.ofNat (b.toNat - 48) ≤ int64Max)) = false from hcond,
            Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; cases h
          · rintro ⟨hall, hev, hmin, _⟩
            have hmono := evalDigits_neg_mono next hnext0 rest (fun x hx => hall x (by simp [hx]))
            have hev' : evalDigits true next rest = v := by simpa [evalDigits, next, d] using hev
            have : v ≤ next := hev' ▸ hmono
            omega
      · have hnb : ¬ IsDigitByteProp b := by simp [isDigitByte, IsDigitByteProp] at hd ⊢; exact hd
        simp [parseDigitsAcc, hd]
        rintro ⟨hb1, hb2⟩ _
        exact False.elim (hnb ⟨hb1, hb2⟩)

theorem parseWholeNumber_sound (text : Bytes) (n : Int)
    (h : parseWholeNumber text = some n) :
    WholeNumberSpec text n := by
  cases text with
  | nil => simp [parseWholeNumber] at h
  | cons b bs =>
      by_cases hm : b == minusByte
      · have hm' : b = minusByte := eq_of_beq hm
        subst hm'
        cases bs with
        | nil => simp [parseWholeNumber] at h
        | cons d ds' =>
            simp [parseWholeNumber] at h
            have hdig := (parseDigitsAcc_neg 0 (by omega) (by decide) (d :: ds') n).mp h
            exact ⟨hdig.2.2.1, hdig.2.2.2, true, d :: ds', by simp, hdig.1, hdig.2.1, Or.inr ⟨rfl, rfl⟩⟩
      · by_cases hp : b == plusByte
        · have hp' : b = plusByte := eq_of_beq hp
          subst hp'
          cases bs with
          | nil => simp [parseWholeNumber, hm] at h
          | cons d ds' =>
              simp [parseWholeNumber, hm] at h
              have hdig := (parseDigitsAcc_nonneg 0 (by omega) (by decide) (d :: ds') n).mp h
              exact ⟨hdig.2.2.1, hdig.2.2.2, false, d :: ds', by simp, hdig.1, hdig.2.1, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        · simp [parseWholeNumber, hm, hp] at h
          have hdig := (parseDigitsAcc_nonneg 0 (by omega) (by decide) (b :: bs) n).mp h
          exact ⟨hdig.2.2.1, hdig.2.2.2, false, b :: bs, by simp, hdig.1, hdig.2.1, Or.inl ⟨rfl, Or.inl rfl⟩⟩

theorem parseWholeNumber_complete (text : Bytes) (n : Int)
    (hspec : WholeNumberSpec text n) :
    parseWholeNumber text = some n := by
  rcases hspec with ⟨hmin, hmax, neg, ds, hne, hall, hev, hfmt⟩
  rcases hfmt with ⟨rfl, htx | htx⟩ | ⟨rfl, htx⟩
  · rw [htx]
    cases ds with
    | nil => exact absurd rfl hne
    | cons d rest =>
        have hd := hall d (by simp)
        have hnm : d ≠ minusByte := by
          intro h
          have := congrArg UInt8.toNat h
          simp [IsDigitByteProp, minusByte] at hd this
          omega
        have hnp : d ≠ plusByte := by
          intro h
          have := congrArg UInt8.toNat h
          simp [IsDigitByteProp, plusByte] at hd this
          omega
        simp [parseWholeNumber, hnm, hnp]
        exact (parseDigitsAcc_nonneg 0 (by omega) (by decide) (d :: rest) n).mpr ⟨hall, hev, hmin, hmax⟩
  · rw [htx]
    cases ds with
    | nil => exact absurd rfl hne
    | cons d rest =>
        simp [parseWholeNumber]
        exact (parseDigitsAcc_nonneg 0 (by omega) (by decide) (d :: rest) n).mpr ⟨hall, hev, hmin, hmax⟩
  · rw [htx]
    cases ds with
    | nil => exact absurd rfl hne
    | cons d rest =>
        simp [parseWholeNumber]
        exact (parseDigitsAcc_neg 0 (by omega) (by decide) (d :: rest) n).mpr ⟨hall, hev, hmin, hmax⟩

theorem parseWholeNumber_overflow_freedom (text : Bytes) (n : Int)
    (h : parseWholeNumber text = some n) :
    int64Min ≤ n ∧ n ≤ int64Max :=
  let hs := parseWholeNumber_sound text n h
  ⟨hs.1, hs.2.1⟩

theorem parseWholeNumber_rejects_bad_inputs (text : Bytes) :
    (text = [] → parseWholeNumber text = none) ∧
    (text = [plusByte] → parseWholeNumber text = none) ∧
    (text = [minusByte] → parseWholeNumber text = none) ∧
    ((∃ b ∈ text, b ≠ plusByte ∧ b ≠ minusByte ∧ ¬ IsDigitByteProp b) →
      parseWholeNumber text = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; subst h; rfl
  · intro h; subst h; rfl
  · intro h; subst h; rfl
  · intro ⟨b, hmem, hnp, hnm, hnd⟩
    cases h : parseWholeNumber text with
    | none => rfl
    | some v =>
        exfalso
        have hs := parseWholeNumber_sound text v h
        rcases hs with ⟨_, _, _, ds, _, hall, _, hfmt⟩
        rcases hfmt with ⟨_, htx | htx⟩ | ⟨_, htx⟩
        · rw [htx] at hmem
          exact hnd (hall b hmem)
        · rw [htx] at hmem
          rcases List.mem_cons.mp hmem with rfl | hbds
          · exact hnp rfl
          · exact hnd (hall b hbds)
        · rw [htx] at hmem
          rcases List.mem_cons.mp hmem with rfl | hbds
          · exact hnm rfl
          · exact hnd (hall b hbds)

/-! ### 3D. Router Matching & Priority Theorems -/

private theorem checkSegmentMatches_isSome_iff (patSeg pathSeg : Bytes)
    (slots : MatchSlots) (paramIdx : Nat) :
    (checkSegmentMatches patSeg pathSeg slots paramIdx).isSome = true ↔
      SegmentMatchesSpec patSeg pathSeg := by
  unfold checkSegmentMatches SegmentMatchesSpec
  by_cases hemp : pathSeg.isEmpty
  · have hnil : pathSeg = [] := List.isEmpty_iff.mp hemp
    simp [hnil]
  · have hne : pathSeg ≠ [] := fun h0 => by subst h0; simp at hemp
    simp [hemp, hne]
    by_cases hnum : patSeg = numberPat
    · simp [hnum]
      cases parseWholeNumber pathSeg with
      | some _ => simp
      | none => by_cases hs : slots.failureSegment = none <;> simp [hs]
    · by_cases hbr : isBraceParam patSeg = true
      · simp [hnum, hbr]
      · simp [hnum, hbr]

theorem checkSegmentMatches_param_accepts_any_nonempty (patSeg pathSeg : Bytes)
    (slots : MatchSlots) (paramIdx : Nat)
    (hparam : isBraceParam patSeg = true) (hpath : pathSeg ≠ []) :
    (checkSegmentMatches patSeg pathSeg slots paramIdx).isSome = true := by
  rw [checkSegmentMatches_isSome_iff]
  unfold SegmentMatchesSpec
  refine ⟨hpath, ?_⟩
  by_cases hnum : patSeg = numberPat
  · simp [hnum]
  · simp [hnum, hparam]

theorem checkSegmentMatches_rejects_empty (patSeg : Bytes) (slots : MatchSlots) (paramIdx : Nat) :
    checkSegmentMatches patSeg [] slots paramIdx = none := by
  simp [checkSegmentMatches]

private theorem checkPatternMatchesAux_isSome_iff :
    ∀ (patSegs reqSegs : List Bytes) (slots : MatchSlots) (paramIdx : Nat),
      (checkPatternMatchesAux patSegs reqSegs slots paramIdx).isSome = true ↔
        ∃ h : patSegs.length = reqSegs.length,
          ∀ i : Nat, (hi : i < reqSegs.length) →
            SegmentMatchesSpec (patSegs[i]'(h ▸ hi)) (reqSegs[i]'hi)
  | [], [], slots, _ => by
      simp [checkPatternMatchesAux]
  | [], _ :: _, _, _ => by
      simp [checkPatternMatchesAux]
  | _ :: _, [], _, _ => by
      simp [checkPatternMatchesAux]
  | p :: ps, r :: rs, slots, paramIdx => by
      simp only [checkPatternMatchesAux]
      cases hseg : checkSegmentMatches p r slots paramIdx with
      | none =>
          have hns : ¬ SegmentMatchesSpec p r := by
            intro hs
            have := (checkSegmentMatches_isSome_iff p r slots paramIdx).mpr hs
            simp [hseg] at this
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
          intro hlen hfor
          exact hns (hfor 0 (by simp))
      | some slots' =>
          have hs0 : SegmentMatchesSpec p r :=
            (checkSegmentMatches_isSome_iff p r slots paramIdx).mp (by simp [hseg])
          have ih := checkPatternMatchesAux_isSome_iff ps rs slots'
            (if isBraceParam p then paramIdx + 1 else paramIdx)
          simp only [ih]
          constructor
          · rintro ⟨hlen, hrest⟩
            refine ⟨by simp [hlen], ?_⟩
            intro i hi
            cases i with
            | zero => exact hs0
            | succ k => exact hrest k (by simpa using hi)
          · rintro ⟨hlen, hall⟩
            refine ⟨by simpa using hlen, ?_⟩
            intro k hk
            exact hall (k + 1) (by simpa using hk)

theorem checkPatternMatches_sound_and_complete (row : RouteRow) (reqSegs : List Bytes) :
    (checkPatternMatches row reqSegs).isSome = true ↔ PatternMatchesSpec row reqSegs := by
  unfold checkPatternMatches PatternMatchesSpec
  by_cases hlen : row.patternSegments.length = reqSegs.length
  · simp [hlen, checkPatternMatchesAux_isSome_iff]
  · simp [hlen]

private theorem methodMatches_iff (routeMethod reqMethod : Bytes) :
    methodMatches routeMethod reqMethod = true ↔ MethodMatchesSpec routeMethod reqMethod := by
  simp [methodMatches, MethodMatchesSpec]

private theorem addAllowedMethod_props (ms : List Bytes) (m : Bytes)
    (hlen : ms.length ≤ maxAllowedMethods) (hnodup : ms.Nodup) :
    (addAllowedMethod ms m).length ≤ maxAllowedMethods ∧
    (addAllowedMethod ms m).Nodup ∧
    (addAllowedMethod ms m) ≠ [] ∧
    (∀ x ∈ addAllowedMethod ms m, x ∈ ms ∨ x = m) ∧
    (m ∈ addAllowedMethod ms m ∨ ms.length = maxAllowedMethods) ∧
    (∀ x ∈ ms, x ∈ addAllowedMethod ms m) ∧
    ms.length ≤ (addAllowedMethod ms m).length := by
  unfold addAllowedMethod
  by_cases hcont : ms.contains m
  · have hm : m ∈ ms := List.contains_iff_mem.mp hcont
    have hne : ms ≠ [] := by intro h0; subst h0; cases hm
    simp [hm, hlen, hnodup, hne]
    intro x hx; exact Or.inl hx
  · have hnm : m ∉ ms := fun h => hcont (List.contains_iff_mem.mpr h)
    by_cases hcap : ms.length ≥ maxAllowedMethods
    · have heq : ms.length = maxAllowedMethods := by omega
      have hne : ms ≠ [] := by intro h0; subst h0; simp [maxAllowedMethods] at heq
      simp [hnm, hnodup, hne, heq]
      intro x hx; exact Or.inl hx
    · have hlt : ms.length < maxAllowedMethods := by omega
      simp [hnm, hcap]
      refine ⟨by omega, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨hnodup, by simp, by intro a ha b hb; simp at hb; subst hb; intro heq; subst heq; exact hnm ha⟩
      · intro x hx; exact Or.inl hx

private structure SearchInv (reqMethod : Bytes) (reqSegs : List Bytes)
    (seen : List RouteRow) (st : SearchState) : Prop where
  didMatch_iff : st.didMatch = true ↔ ∃ r ∈ seen, PatternMatchesSpec r reqSegs
  no_match_state : st.didMatch = false →
    st.mostLiteral = -1 ∧ st.chosenRow = none ∧ st.allowedMethods = [] ∧ st.outRateLimiter = 0
  match_state : st.didMatch = true →
    0 ≤ st.mostLiteral ∧
    (∃ r ∈ seen, PatternMatchesSpec r reqSegs ∧ (r.literalCount : Int) = st.mostLiteral) ∧
    (∀ r ∈ seen, PatternMatchesSpec r reqSegs → (r.literalCount : Int) ≤ st.mostLiteral) ∧
    st.allowedMethods ≠ []
  allowed_bounds : st.allowedMethods.length ≤ maxAllowedMethods ∧ st.allowedMethods.Nodup
  allowed_sound : ∀ m ∈ st.allowedMethods,
    ∃ r ∈ seen, PatternMatchesSpec r reqSegs ∧ (r.literalCount : Int) = st.mostLiteral ∧ r.method = m
  allowed_complete : ∀ r ∈ seen, PatternMatchesSpec r reqSegs →
    (r.literalCount : Int) = st.mostLiteral →
    r.method ∈ st.allowedMethods ∨ st.allowedMethods.length = maxAllowedMethods
  chosen_none : st.chosenRow = none →
    ∀ r ∈ seen, PatternMatchesSpec r reqSegs →
      (r.literalCount : Int) = st.mostLiteral → ¬ MethodMatchesSpec r.method reqMethod
  chosen_some : ∀ c, st.chosenRow = some c →
    c ∈ seen ∧ PatternMatchesSpec c reqSegs ∧
    (c.literalCount : Int) = st.mostLiteral ∧ MethodMatchesSpec c.method reqMethod ∧
    ∃ idx : Nat, seen[idx]? = some c ∧
      ∀ (j : Nat), j < idx → ∀ r, seen[j]? = some r →
        PatternMatchesSpec r reqSegs → (r.literalCount : Int) = st.mostLiteral →
        ¬ MethodMatchesSpec r.method reqMethod
  chosen_slots : ∀ c, st.chosenRow = some c →
    checkPatternMatches c reqSegs = some st.outSlots

private theorem searchInv_init (reqMethod : Bytes) (reqSegs : List Bytes) :
    SearchInv reqMethod reqSegs [] {} where
  didMatch_iff := by simp
  no_match_state := by intro _; exact ⟨rfl, rfl, rfl, rfl⟩
  match_state := by intro h; simp at h
  allowed_bounds := by simp
  allowed_sound := by intro m hm; simp at hm
  allowed_complete := by intro r hr; simp at hr
  chosen_none := by intro _ r hr; simp at hr
  chosen_some := by intro c hc; simp at hc
  chosen_slots := by intro c hc; simp at hc

private theorem list_getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  simp [List.getElem?_append_left hi]

private theorem searchInv_step (reqMethod : Bytes) (reqSegs : List Bytes)
    (seen : List RouteRow) (row : RouteRow) (st : SearchState)
    (hinv : SearchInv reqMethod reqSegs seen st) :
    SearchInv reqMethod reqSegs (seen ++ [row]) (stepRouteRow reqMethod reqSegs row st) := by
  cases hpat : checkPatternMatches row reqSegs with
  | none =>
      have hstep : stepRouteRow reqMethod reqSegs row st = st := by
        simp [stepRouteRow, hpat]
      rw [hstep]
      have hns : ¬ PatternMatchesSpec row reqSegs := by
        intro hs
        have := (checkPatternMatches_sound_and_complete row reqSegs).mpr hs
        simp [hpat] at this
      refine ⟨?_, ?_, ?_, hinv.allowed_bounds, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hinv.didMatch_iff]
        constructor
        · rintro ⟨r, hr, hpr⟩; exact ⟨r, by simp [hr], hpr⟩
        · rintro ⟨r, hr, hpr⟩
          rcases List.mem_append.mp hr with hr | hr
          · exact ⟨r, hr, hpr⟩
          · simp at hr; subst hr; exact absurd hpr hns
      · exact hinv.no_match_state
      · intro hm
        have hm' := hinv.match_state hm
        refine ⟨hm'.1, ?_, ?_, hm'.2.2.2⟩
        · rcases hm'.2.1 with ⟨r, hr, hpr, hlit⟩; exact ⟨r, by simp [hr], hpr, hlit⟩
        · intro r hr hpr
          rcases List.mem_append.mp hr with hr | hr
          · exact hm'.2.2.1 r hr hpr
          · simp at hr; subst hr; exact absurd hpr hns
      · intro m hm
        rcases hinv.allowed_sound m hm with ⟨r, hr, hpr, hlit, hrm⟩
        exact ⟨r, by simp [hr], hpr, hlit, hrm⟩
      · intro r hr hpr hlit
        rcases List.mem_append.mp hr with hr | hr
        · exact hinv.allowed_complete r hr hpr hlit
        · simp at hr; subst hr; exact absurd hpr hns
      · intro hnone r hr hpr hlit
        rcases List.mem_append.mp hr with hr | hr
        · exact hinv.chosen_none hnone r hr hpr hlit
        · simp at hr; subst hr; exact absurd hpr hns
      · intro c hc
        rcases hinv.chosen_some c hc with ⟨hcin, hcp, hclit, hcm, idx, hget, hfirst⟩
        have hidx : idx < seen.length := by
          cases hlen : seen[idx]? with
          | none => simp [hlen] at hget
          | some _ => exact (List.getElem?_eq_some_iff.mp hlen).1
        refine ⟨by simp [hcin], hcp, hclit, hcm, idx, ?_, ?_⟩
        · rw [list_getElem?_append_left seen [row] idx hidx]; exact hget
        · intro j hj r hr hpr hlit
          rw [list_getElem?_append_left seen [row] j (by omega)] at hr
          exact hfirst j hj r hr hpr hlit
      · intro c hc
        exact hinv.chosen_slots c hc
  | some candSlots =>
      have hprow : PatternMatchesSpec row reqSegs :=
        (checkPatternMatches_sound_and_complete row reqSegs).mp (by simp [hpat])
      by_cases hlt : (row.literalCount : Int) < st.mostLiteral
      · have hstep : stepRouteRow reqMethod reqSegs row st = st := by
          simp [stepRouteRow, hpat, hlt]
        rw [hstep]
        have hdm : st.didMatch = true := by
          by_cases h : st.didMatch = true
          · exact h
          · have hf : st.didMatch = false := by cases hd : st.didMatch <;> simp_all
            have hnm := (hinv.no_match_state hf).1
            omega
        have hm' := hinv.match_state hdm
        refine ⟨?_, ?_, ?_, hinv.allowed_bounds, ?_, ?_, ?_, ?_, ?_⟩
        · constructor
          · intro _; exact ⟨row, by simp, hprow⟩
          · intro _; exact hdm
        · intro h; simp only [hdm] at h; cases h
        · intro _
          refine ⟨hm'.1, ?_, ?_, hm'.2.2.2⟩
          · rcases hm'.2.1 with ⟨r, hr, hpr, hlit⟩; exact ⟨r, by simp [hr], hpr, hlit⟩
          · intro r hr hpr
            rcases List.mem_append.mp hr with hr | hr
            · exact hm'.2.2.1 r hr hpr
            · simp at hr; subst hr; omega
        · intro m hm
          rcases hinv.allowed_sound m hm with ⟨r, hr, hpr, hlit, hrm⟩
          exact ⟨r, by simp [hr], hpr, hlit, hrm⟩
        · intro r hr hpr hlit
          rcases List.mem_append.mp hr with hr | hr
          · exact hinv.allowed_complete r hr hpr hlit
          · simp at hr; subst hr; omega
        · intro hnone r hr hpr hlit
          rcases List.mem_append.mp hr with hr | hr
          · exact hinv.chosen_none hnone r hr hpr hlit
          · simp at hr; subst hr; omega
        · intro c hc
          rcases hinv.chosen_some c hc with ⟨hcin, hcp, hclit, hcm, idx, hget, hfirst⟩
          have hidx : idx < seen.length := (List.getElem?_eq_some_iff.mp hget).1
          refine ⟨by simp [hcin], hcp, hclit, hcm, idx, ?_, ?_⟩
          · rw [list_getElem?_append_left seen [row] idx hidx]; exact hget
          · intro j hj r hr hpr hlit
            rw [list_getElem?_append_left seen [row] j (by omega)] at hr
            exact hfirst j hj r hr hpr hlit
        · intro c hc
          exact hinv.chosen_slots c hc
      · by_cases hgt : (row.literalCount : Int) > st.mostLiteral
        · have hnotlt : ¬ ((row.literalCount : Int) < st.mostLiteral) := by omega
          have hstep : stepRouteRow reqMethod reqSegs row st =
              { mostLiteral := (row.literalCount : Int)
              , didMatch := true
              , chosenRow := if methodMatches row.method reqMethod then some row else none
              , outSlots := candSlots
              , allowedMethods := addAllowedMethod [] row.method
              , outRateLimiter := row.rateLimiterId } := by
            simp [stepRouteRow, hpat, hnotlt, hgt]
            split <;> simp
          rw [hstep]
          have ham := addAllowedMethod_props [] row.method (by simp) (by simp)
          refine ⟨?_, ?_, ?_, ⟨ham.1, ham.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro _; exact ⟨row, by simp, hprow⟩
            · intro _; rfl
          · intro h; simp at h
          · intro _
            dsimp only
            refine ⟨by omega, ⟨row, by simp, hprow, rfl⟩, ?_, ham.2.2.1⟩
            intro r hr hpr
            rcases List.mem_append.mp hr with hr | hr
            · have hdm : st.didMatch = true := hinv.didMatch_iff.mpr ⟨r, hr, hpr⟩
              have hle := (hinv.match_state hdm).2.2.1 r hr hpr
              omega
            · simp at hr; subst hr; exact Int.le_refl _
          · intro m hm
            dsimp only at hm ⊢
            rcases ham.2.2.2.1 m hm with hm0 | rfl
            · cases hm0
            · exact ⟨row, by simp, hprow, rfl, rfl⟩
          · intro r hr hpr hlit
            dsimp only at hlit ⊢
            rcases List.mem_append.mp hr with hr | hr
            · have hdm : st.didMatch = true := hinv.didMatch_iff.mpr ⟨r, hr, hpr⟩
              have hle := (hinv.match_state hdm).2.2.1 r hr hpr
              omega
            · simp at hr; subst hr
              rcases ham.2.2.2.2.1 with hm0 | hcap
              · exact Or.inl hm0
              · exact Or.inr (by have := ham.1; have := ham.2.2.2.2.2.2; omega)
          · intro hnone r hr hpr hlit
            dsimp only at hnone hlit ⊢
            rcases List.mem_append.mp hr with hr | hr
            · have hdm : st.didMatch = true := hinv.didMatch_iff.mpr ⟨r, hr, hpr⟩
              have hle := (hinv.match_state hdm).2.2.1 r hr hpr
              omega
            · simp at hr; subst hr
              simp at hnone
              intro hm
              have hm' := (methodMatches_iff r.method reqMethod).mpr hm
              simp [hm'] at hnone
          · intro c hc
            dsimp only at hc ⊢
            simp at hc
            rcases hc with ⟨hmm, rfl⟩
            refine ⟨by simp, hprow, rfl, (methodMatches_iff row.method reqMethod).mp hmm, seen.length, ?_, ?_⟩
            · simp
            · intro j hj r hr hpr hlit
              rw [list_getElem?_append_left seen [row] j hj] at hr
              have hrmem : r ∈ seen := List.mem_of_getElem? hr
              have hdm : st.didMatch = true := hinv.didMatch_iff.mpr ⟨r, hrmem, hpr⟩
              have hle := (hinv.match_state hdm).2.2.1 r hrmem hpr
              omega
          · intro c hc
            dsimp only at hc ⊢
            simp at hc
            rcases hc with ⟨_, rfl⟩
            exact hpat
        · have heq : (row.literalCount : Int) = st.mostLiteral := by omega
          have hnotlt : ¬ ((row.literalCount : Int) < st.mostLiteral) := by omega
          have hnotgt : ¬ ((row.literalCount : Int) > st.mostLiteral) := by omega
          have hstep : stepRouteRow reqMethod reqSegs row st =
              { mostLiteral := st.mostLiteral
              , didMatch := true
              , chosenRow := if st.chosenRow.isNone && methodMatches row.method reqMethod then some row else st.chosenRow
              , outSlots := if st.chosenRow.isNone && methodMatches row.method reqMethod then candSlots else st.outSlots
              , allowedMethods := addAllowedMethod st.allowedMethods row.method
              , outRateLimiter := if st.outRateLimiter == 0 then row.rateLimiterId else st.outRateLimiter } := by
            simp [stepRouteRow, hpat, hnotlt, hnotgt]
            split <;> simp
          rw [hstep]
          have hdm : st.didMatch = true := by
            by_cases h : st.didMatch = true
            · exact h
            · have hf : st.didMatch = false := by cases hd : st.didMatch <;> simp_all
              have hnm := (hinv.no_match_state hf).1
              omega
          have hm' := hinv.match_state hdm
          have ham := addAllowedMethod_props st.allowedMethods row.method
            hinv.allowed_bounds.1 hinv.allowed_bounds.2
          refine ⟨?_, ?_, ?_, ⟨ham.1, ham.2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
          · constructor
            · intro _; exact ⟨row, by simp, hprow⟩
            · intro _; rfl
          · intro h; simp at h
          · intro _
            refine ⟨hm'.1, ?_, ?_, ham.2.2.1⟩
            · rcases hm'.2.1 with ⟨r, hr, hpr, hlit⟩; exact ⟨r, by simp [hr], hpr, hlit⟩
            · intro r hr hpr
              rcases List.mem_append.mp hr with hr | hr
              · exact hm'.2.2.1 r hr hpr
              · simp at hr; subst hr; exact Int.le_of_eq heq
          · intro m hm
            rcases ham.2.2.2.1 m hm with hm0 | rfl
            · rcases hinv.allowed_sound m hm0 with ⟨r, hr, hpr, hlit, hrm⟩
              exact ⟨r, by simp [hr], hpr, hlit, hrm⟩
            · exact ⟨row, by simp, hprow, heq, rfl⟩
          · intro r hr hpr hlit
            dsimp only at hlit ⊢
            rcases List.mem_append.mp hr with hr | hr
            · rcases hinv.allowed_complete r hr hpr hlit with hm0 | hcap
              · exact Or.inl (ham.2.2.2.2.2.1 _ hm0)
              · exact Or.inr (by have := ham.1; have := ham.2.2.2.2.2.2; omega)
            · simp at hr; subst hr
              rcases ham.2.2.2.2.1 with hm0 | hcap
              · exact Or.inl hm0
              · exact Or.inr (by have := ham.1; have := ham.2.2.2.2.2.2; omega)
          · intro hnone r hr hpr hlit
            dsimp only at hnone ⊢
            cases hch : st.chosenRow with
            | some c => simp [hch] at hnone
            | none =>
                simp [hch] at hnone
                rcases List.mem_append.mp hr with hr | hr
                · exact hinv.chosen_none hch r hr hpr hlit
                · simp at hr; subst hr
                  intro hm
                  have hm' := (methodMatches_iff r.method reqMethod).mpr hm
                  simp [hm'] at hnone
          · intro c hc
            dsimp only at hc ⊢
            cases hch : st.chosenRow with
            | some c₀ =>
                simp [hch] at hc
                subst hc
                rcases hinv.chosen_some c₀ hch with ⟨hcin, hcp, hclit, hcm, idx, hget, hfirst⟩
                have hidx : idx < seen.length := (List.getElem?_eq_some_iff.mp hget).1
                refine ⟨by simp [hcin], hcp, hclit, hcm, idx, ?_, ?_⟩
                · rw [list_getElem?_append_left seen [row] idx hidx]; exact hget
                · intro j hj r hr hpr hlit
                  rw [list_getElem?_append_left seen [row] j (by omega)] at hr
                  exact hfirst j hj r hr hpr hlit
            | none =>
                simp [hch] at hc
                rcases hc with ⟨hmm, rfl⟩
                refine ⟨by simp, hprow, heq, (methodMatches_iff row.method reqMethod).mp hmm, seen.length, ?_, ?_⟩
                · simp
                · intro j hj r hr hpr hlit
                  rw [list_getElem?_append_left seen [row] j hj] at hr
                  have hrmem : r ∈ seen := List.mem_of_getElem? hr
                  exact hinv.chosen_none hch r hrmem hpr hlit
          · intro c hc
            dsimp only at hc ⊢
            cases hch : st.chosenRow with
            | some c₀ =>
                simp [hch] at hc
                subst hc
                simp [hinv.chosen_slots c₀ hch]
            | none =>
                simp [hch] at hc
                rcases hc with ⟨hmm, rfl⟩
                simp [hmm, hpat]

private theorem findRouteAux_inv (reqMethod : Bytes) (reqSegs : List Bytes)
    (seen rows : List RouteRow) (st : SearchState)
    (hinv : SearchInv reqMethod reqSegs seen st) :
    SearchInv reqMethod reqSegs (seen ++ rows) (findRouteAux reqMethod reqSegs rows st) := by
  induction rows generalizing seen st with
  | nil => simpa [findRouteAux] using hinv
  | cons row rest ih =>
      simp only [findRouteAux]
      have hstep := searchInv_step reqMethod reqSegs seen row st hinv
      have hih := ih (seen ++ [row]) (stepRouteRow reqMethod reqSegs row st) hstep
      simpa [List.append_assoc] using hih

private theorem findRoute_inv (router : List RouteRow) (reqMethod : Bytes) (reqSegs : List Bytes) :
    SearchInv reqMethod reqSegs router (findRouteAux reqMethod reqSegs router {}) := by
  simpa using findRouteAux_inv reqMethod reqSegs [] router {} (searchInv_init reqMethod reqSegs)

theorem findRoute_not_found_iff (router : List RouteRow) (reqMethod : Bytes) (reqSegs : List Bytes) :
    (findRoute router reqMethod reqSegs).kind = .NOT_FOUND ↔ ¬ HasMatchingRow router reqSegs := by
  have hinv := findRoute_inv router reqMethod reqSegs
  unfold findRoute HasMatchingRow
  by_cases hdm : (findRouteAux reqMethod reqSegs router {}).didMatch = true
  · simp only [hdm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases (findRouteAux reqMethod reqSegs router {}).chosenRow with
    | none => simp [hinv.didMatch_iff.mp hdm]
    | some _ => simp [hinv.didMatch_iff.mp hdm]
  · have hf : (findRouteAux reqMethod reqSegs router {}).didMatch = false := by
      cases h : (findRouteAux reqMethod reqSegs router {}).didMatch <;> simp_all
    simp only [hf, Bool.not_false, ↓reduceIte]
    constructor
    · intro _ hmatch
      have := hinv.didMatch_iff.mpr hmatch
      simp [hf] at this
    · intro _; trivial

theorem findRoute_literal_priority (router : List RouteRow) (reqMethod : Bytes) (reqSegs : List Bytes)
    (chosen : RouteRow)
    (hfound : (findRoute router reqMethod reqSegs).kind = .FOUND)
    (hchosen : (findRoute router reqMethod reqSegs).chosenRow = some chosen) :
    chosen ∈ router ∧
    PatternMatchesSpec chosen reqSegs ∧
    MethodMatchesSpec chosen.method reqMethod ∧
    IsMaxLiteralForPath router reqSegs chosen.literalCount ∧
    ∃ idx : Nat, router[idx]? = some chosen ∧
      ∀ (j : Nat), j < idx → ∀ r, router[j]? = some r →
        PatternMatchesSpec r reqSegs → r.literalCount = chosen.literalCount →
        ¬ MethodMatchesSpec r.method reqMethod := by
  have hinv := findRoute_inv router reqMethod reqSegs
  unfold findRoute at hfound hchosen
  by_cases hdm : (findRouteAux reqMethod reqSegs router {}).didMatch = true
  · simp [hdm] at hfound hchosen
    cases hch : (findRouteAux reqMethod reqSegs router {}).chosenRow with
    | none => simp [hch] at hfound
    | some c =>
        simp [hch] at hchosen
        subst hchosen
        rcases hinv.chosen_some c hch with ⟨hcin, hcp, hclit, hcm, idx, hget, hfirst⟩
        have hm := (hinv.match_state hdm).2.2.1
        refine ⟨hcin, hcp, hcm, ⟨⟨c, hcin, hcp, rfl⟩, ?_⟩, idx, hget, ?_⟩
        · intro r hr hpr
          have := hm r hr hpr
          omega
        · intro j hj r hr hpr hlit
          exact hfirst j hj r hr hpr (by omega)
  · have hf : (findRouteAux reqMethod reqSegs router {}).didMatch = false := by
      cases h : (findRouteAux reqMethod reqSegs router {}).didMatch <;> simp_all
    simp [hf] at hfound

theorem findRoute_method_not_allowed_iff (router : List RouteRow) (reqMethod : Bytes)
    (reqSegs : List Bytes) :
    (findRoute router reqMethod reqSegs).kind = .METHOD_NOT_ALLOWED ↔
      (HasMatchingRow router reqSegs ∧
       ∀ m, IsMaxLiteralForPath router reqSegs m →
         ∀ r ∈ router, PatternMatchesSpec r reqSegs → r.literalCount = m →
           ¬ MethodMatchesSpec r.method reqMethod) := by
  have hinv := findRoute_inv router reqMethod reqSegs
  unfold findRoute HasMatchingRow
  by_cases hdm : (findRouteAux reqMethod reqSegs router {}).didMatch = true
  · have hmatch := hinv.didMatch_iff.mp hdm
    have hm := hinv.match_state hdm
    cases hch : (findRouteAux reqMethod reqSegs router {}).chosenRow with
    | none =>
        simp only [hdm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch]
        constructor
        · intro _
          refine ⟨hmatch, ?_⟩
          intro m hmax r hr hpr hlit
          rcases hmax with ⟨⟨r₀, hr₀, hp₀, rfl⟩, hmmax⟩
          have hle1 := hm.2.2.1 r₀ hr₀ hp₀
          rcases hm.2.1 with ⟨r₁, hr₁, hp₁, hlit₁⟩
          have hle2 := hmmax r₁ hr₁ hp₁
          have heq : (r.literalCount : Int) = (findRouteAux reqMethod reqSegs router {}).mostLiteral := by
            omega
          exact hinv.chosen_none hch r hr hpr heq
        · intro _; trivial
    | some c =>
        simp only [hdm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hch]
        constructor
        · intro h; cases h
        · rintro ⟨_, hno⟩
          exfalso
          rcases hinv.chosen_some c hch with ⟨hcin, hcp, hclit, hcm, _⟩
          have hmax : IsMaxLiteralForPath router reqSegs c.literalCount := by
            refine ⟨⟨c, hcin, hcp, rfl⟩, ?_⟩
            intro r hr hpr
            have := hm.2.2.1 r hr hpr
            omega
          exact hno c.literalCount hmax c hcin hcp rfl hcm
  · have hf : (findRouteAux reqMethod reqSegs router {}).didMatch = false := by
      cases h : (findRouteAux reqMethod reqSegs router {}).didMatch <;> simp_all
    simp only [hf, Bool.not_false, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨⟨r, hr, hpr⟩, _⟩
      have := hinv.didMatch_iff.mpr ⟨r, hr, hpr⟩
      simp [hf] at this

theorem findRoute_allowed_methods_bounds (router : List RouteRow) (reqMethod : Bytes)
    (reqSegs : List Bytes)
    (hmna : (findRoute router reqMethod reqSegs).kind = .METHOD_NOT_ALLOWED) :
    let res := findRoute router reqMethod reqSegs
    1 ≤ res.allowedMethods.length ∧
    res.allowedMethods.length ≤ maxAllowedMethods ∧
    res.allowedMethods.Nodup ∧
    (∀ m ∈ res.allowedMethods,
      ∃ r ∈ router, PatternMatchesSpec r reqSegs ∧
        IsMaxLiteralForPath router reqSegs r.literalCount ∧ r.method = m) := by
  have hinv := findRoute_inv router reqMethod reqSegs
  unfold findRoute at hmna ⊢
  by_cases hdm : (findRouteAux reqMethod reqSegs router {}).didMatch = true
  · cases hch : (findRouteAux reqMethod reqSegs router {}).chosenRow with
    | some c => simp [hdm, hch] at hmna
    | none =>
        simp [hdm, hch]
        have hm := hinv.match_state hdm
        have hne : (findRouteAux reqMethod reqSegs router {}).allowedMethods ≠ [] := hm.2.2.2
        have hlen1 : 1 ≤ (findRouteAux reqMethod reqSegs router {}).allowedMethods.length := by
          cases h : (findRouteAux reqMethod reqSegs router {}).allowedMethods with
          | nil => exact absurd h hne
          | cons _ _ => simp
        refine ⟨hlen1, hinv.allowed_bounds.1, hinv.allowed_bounds.2, ?_⟩
        intro m hmem
        rcases hinv.allowed_sound m hmem with ⟨r, hr, hpr, hlit, rfl⟩
        refine ⟨r, hr, hpr, ⟨⟨r, hr, hpr, rfl⟩, ?_⟩, rfl⟩
        intro r' hr' hpr'
        have := hm.2.2.1 r' hr' hpr'
        omega
  · have hf : (findRouteAux reqMethod reqSegs router {}).didMatch = false := by
      cases h : (findRouteAux reqMethod reqSegs router {}).didMatch <;> simp_all
    simp [hf] at hmna

theorem findRoute_head_falls_back_to_get (router : List RouteRow) (reqSegs : List Bytes)
    (rGet : RouteRow)
    (hmem : rGet ∈ router)
    (hget : rGet.method = getBytes)
    (hmatch : PatternMatchesSpec rGet reqSegs)
    (hmax : IsMaxLiteralForPath router reqSegs rGet.literalCount) :
    (findRoute router headBytes reqSegs).kind = .FOUND := by
  by_cases hnf : (findRoute router headBytes reqSegs).kind = .NOT_FOUND
  · exfalso
    exact (findRoute_not_found_iff router headBytes reqSegs).mp hnf ⟨rGet, hmem, hmatch⟩
  · by_cases hmna : (findRoute router headBytes reqSegs).kind = .METHOD_NOT_ALLOWED
    · exfalso
      have hspec := (findRoute_method_not_allowed_iff router headBytes reqSegs).mp hmna
      exact hspec.2 rGet.literalCount hmax rGet hmem hmatch rfl (Or.inr ⟨rfl, hget⟩)
    · cases hk : (findRoute router headBytes reqSegs).kind with
      | FOUND => rfl
      | METHOD_NOT_ALLOWED => exact absurd hk hmna
      | NOT_FOUND => exact absurd hk hnf

theorem fillRouteValues_bounds (patSegs reqSegs : List Bytes) :
    (fillRouteValues patSegs reqSegs).length ≤ patSegs.length := by
  unfold fillRouteValues
  induction patSegs generalizing reqSegs with
  | nil => simp [fillRouteValuesAux]
  | cons p ps ih =>
      cases reqSegs with
      | nil => simp [fillRouteValuesAux]
      | cons r rs =>
          simp only [fillRouteValuesAux]
          have hih := ih rs
          split <;> simp <;> omega

theorem fillRouteValues_sound (patSegs reqSegs : List Bytes) (rv : RouteValue)
    (hmem : rv ∈ fillRouteValues patSegs reqSegs) :
    ∃ (p r : Bytes), p ∈ patSegs ∧ r ∈ reqSegs ∧
      p.length ≥ 3 ∧ p.head? = some lbraceByte ∧ p.getLast? = some rbraceByte ∧
      rv.name = (p.drop 1).dropLast ∧ rv.value = r := by
  unfold fillRouteValues at hmem
  induction patSegs generalizing reqSegs with
  | nil => simp [fillRouteValuesAux] at hmem
  | cons p ps ih =>
      cases reqSegs with
      | nil => simp [fillRouteValuesAux] at hmem
      | cons r rs =>
          simp only [fillRouteValuesAux] at hmem
          split at hmem
          · rename_i h
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact ⟨p, r, by simp, by simp, h.1.1, h.1.2, h.2, rfl, rfl⟩
            · rcases ih rs hrest with ⟨p', r', hp', hr', hlen, hhd, hlast, hnm, hv⟩
              exact ⟨p', r', by simp [hp'], by simp [hr'], hlen, hhd, hlast, hnm, hv⟩
          · rcases ih rs hmem with ⟨p', r', hp', hr', hlen, hhd, hlast, hnm, hv⟩
            exact ⟨p', r', by simp [hp'], by simp [hr'], hlen, hhd, hlast, hnm, hv⟩

theorem findRoute_found_slots_from_chosen (router : List RouteRow) (reqMethod : Bytes)
    (reqSegs : List Bytes) (chosen : RouteRow)
    (hfound : (findRoute router reqMethod reqSegs).kind = .FOUND)
    (hchosen : (findRoute router reqMethod reqSegs).chosenRow = some chosen) :
    checkPatternMatches chosen reqSegs = some (findRoute router reqMethod reqSegs).slots := by
  have hinv := findRoute_inv router reqMethod reqSegs
  unfold findRoute at hfound hchosen ⊢
  by_cases hdm : (findRouteAux reqMethod reqSegs router {}).didMatch = true
  · simp [hdm] at hfound hchosen ⊢
    cases hch : (findRouteAux reqMethod reqSegs router {}).chosenRow with
    | none => simp [hch] at hfound
    | some c =>
        simp [hch] at hchosen
        subst hchosen
        exact hinv.chosen_slots c hch
  · have hf : (findRouteAux reqMethod reqSegs router {}).didMatch = false := by
      cases h : (findRouteAux reqMethod reqSegs router {}).didMatch <;> simp_all
    simp [hf] at hfound

theorem parseRequestTarget_route_roundtrip (router : List RouteRow) (reqMethod target : Bytes)
    (pt : ParsedTarget) (chosen : RouteRow)
    (htarg : parseRequestTarget target = some pt)
    (hfound : (findRoute router reqMethod pt.pathParts).kind = .FOUND)
    (hchosen : (findRoute router reqMethod pt.pathParts).chosenRow = some chosen) :
    let res := findRoute router reqMethod pt.pathParts
    pt.pathParts.length ≤ maxPathPartCount ∧
    chosen ∈ router ∧
    PatternMatchesSpec chosen pt.pathParts ∧
    checkPatternMatches chosen pt.pathParts = some res.slots ∧
    res.routeValues.length ≤ maxPathPartCount ∧
    ∀ rv ∈ res.routeValues,
      rv.value ∈ pt.pathParts ∧ slashByte ∉ rv.value ∧ rv.value ≠ [] := by
  have hpt := parseRequestTarget_sound target pt htarg
  have hprio := findRoute_literal_priority router reqMethod pt.pathParts chosen hfound hchosen
  have hslots := findRoute_found_slots_from_chosen router reqMethod pt.pathParts chosen hfound hchosen
  have hrvBound : (findRoute router reqMethod pt.pathParts).routeValues.length ≤ maxPathPartCount := by
    unfold findRoute at hfound hchosen ⊢
    by_cases hdm : (findRouteAux reqMethod pt.pathParts router {}).didMatch = true
    · simp only [hdm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound hchosen ⊢
      cases hch : (findRouteAux reqMethod pt.pathParts router {}).chosenRow with
      | none => simp [hch] at hfound
      | some c =>
          simp only [hch, Option.some.injEq] at hchosen ⊢
          subst hchosen
          have hlenEq : c.patternSegments.length = pt.pathParts.length := hprio.2.1.1
          have hfb := fillRouteValues_bounds c.patternSegments pt.pathParts
          omega
    · have hf : (findRouteAux reqMethod pt.pathParts router {}).didMatch = false := by
        cases h : (findRouteAux reqMethod pt.pathParts router {}).didMatch <;> simp_all
      simp [hf] at hfound
  refine ⟨hpt.2.1, hprio.1, hprio.2.1, hslots, hrvBound, ?_⟩
  intro rv hrv
  have hmemParts : rv.value ∈ pt.pathParts := by
    unfold findRoute at hfound hchosen hrv
    by_cases hdm : (findRouteAux reqMethod pt.pathParts router {}).didMatch = true
    · simp only [hdm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfound hchosen hrv
      cases hch : (findRouteAux reqMethod pt.pathParts router {}).chosenRow with
      | none => simp [hch] at hfound
      | some c =>
          simp only [hch, Option.some.injEq] at hchosen hrv
          subst hchosen
          rcases fillRouteValues_sound c.patternSegments pt.pathParts rv hrv with ⟨_, r, _, hr, _, _, _, _, hval⟩
          rw [hval]
          exact hr
    · have hf : (findRouteAux reqMethod pt.pathParts router {}).didMatch = false := by
        cases h : (findRouteAux reqMethod pt.pathParts router {}).didMatch <;> simp_all
      simp [hf] at hfound
  refine ⟨hmemParts, hpt.2.2.2.2.2.1 rv.value hmemParts, ?_⟩
  rcases List.getElem_of_mem hmemParts with ⟨idx, hidx, hEq⟩
  rw [← hEq]
  exact (hprio.2.1.2 idx hidx).1

/-! ## 4. Vectors (Curated Adversarial + Bounded Exhaustive) -/

structure SplitVector where
  path : Bytes
  expectedOk : Bool
  expectedSegments : List Bytes
  deriving Repr

def makeSplitVector (path : Bytes) : SplitVector :=
  match splitPathIntoSegments path maxPathPartCount with
  | none => { path := path, expectedOk := false, expectedSegments := [] }
  | some segs => { path := path, expectedOk := true, expectedSegments := segs }

def allWordsOver (alphabet : List UInt8) : Nat → List Bytes
  | 0 => [[]]
  | n + 1 =>
      let prev := allWordsOver alphabet n
      alphabet.flatMap (fun b => prev.map (fun w => b :: w))

def curatedSplitPaths : List Bytes :=
  [ bytesOf ""
  , bytesOf "/"
  , bytesOf "//"
  , bytesOf "///"
  , bytesOf "/////////////"
  , bytesOf "a"
  , bytesOf "/a"
  , bytesOf "//a"
  , bytesOf "///a"
  , bytesOf "/a/"
  , bytesOf "/a//"
  , bytesOf "/a//b"
  , bytesOf "///a/b//c/"
  , bytesOf "/a?b/c"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12"
  , bytesOf "//1/2/3/4/5/6/7/8/9/10/11/12"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10//11"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12/"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12/13"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11//12"
  , bytesOf "/a////////////"
  , bytesOf "/acme/v1/items/42"
  , bytesOf "/acme/v1/items/"
  ]

def exhaustiveSplitPaths : List Bytes :=
  let ab1 := [47, 97] -- '/', 'a'
  let ab2 := [47, 97, 98] -- '/', 'a', 'b'
  allWordsOver ab1 0 ++ allWordsOver ab1 1 ++ allWordsOver ab1 2 ++
    allWordsOver ab1 3 ++ allWordsOver ab1 4 ++ allWordsOver ab1 5 ++
    allWordsOver ab2 3

def splitVectors : List SplitVector :=
  (curatedSplitPaths ++ exhaustiveSplitPaths).map makeSplitVector

structure TargetVector where
  target : Bytes
  expectedOk : Bool
  expectedTargetPath : Bytes
  expectedQueryString : Bytes
  expectedParts : List Bytes
  deriving Repr

def makeTargetVector (target : Bytes) : TargetVector :=
  match parseRequestTarget target with
  | none =>
      { target := target
      , expectedOk := false
      , expectedTargetPath := []
      , expectedQueryString := []
      , expectedParts := [] }
  | some parsed =>
      { target := target
      , expectedOk := true
      , expectedTargetPath := parsed.targetPath
      , expectedQueryString := parsed.queryString
      , expectedParts := parsed.pathParts }

def curatedTargets : List Bytes :=
  [ bytesOf ""
  , bytesOf "a"
  , bytesOf "http://example.com/a"
  , bytesOf "*"
  , bytesOf "/"
  , bytesOf "///"
  , bytesOf "/////////////"
  , bytesOf "/a"
  , bytesOf "//a/b"
  , bytesOf "/a/"
  , bytesOf "/a//b"
  , bytesOf "/?"
  , bytesOf "/?a=1"
  , bytesOf "/a?"
  , bytesOf "/a?x=1&y=2"
  , bytesOf "/a?x=1?y=2"
  , bytesOf "/?/"
  , bytesOf "/a#frag"
  , bytesOf "/a?x=1#frag"
  , bytesOf "/!~*"
  , bytesOf "/a/../b"
  , bytesOf "/a b"
  , bytesOf "/a?x=1 2"
  , [47, 97, 0, 98]
  , [47, 97, 9, 98]
  , [47, 97, 10, 98]
  , [47, 97, 13, 98]
  , [47, 97, 31, 98]
  , [47, 97, 127, 98]
  , [47, 97, 128, 98]
  , [47, 99, 97, 102, 0xc3, 0xa9]
  , [47, 97, 255]
  , [32, 47, 97]
  , [0, 47]
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12?x=1/2/3/4"
  , bytesOf "//1/2/3/4/5/6/7/8/9/10/11/12"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12/"
  , bytesOf "/1/2/3/4/5/6/7/8/9/10/11/12/13"
  , bytesOf "/a////////////"
  ]

def exhaustiveTargets : List Bytes :=
  let boundaryBytes : List UInt8 := [0, 9, 10, 13, 31, 32, 33, 35, 47, 63, 65, 126, 127, 128, 255]
  let single := boundaryBytes.map (fun b => [b])
  let pairSlash := boundaryBytes.map (fun b => [47, b])
  let smallAlph := [47, 97, 63, 32, 10, 127] -- '/', 'a', '?', ' ', '\n', DEL
  let triples := (allWordsOver smallAlph 2).map (fun w => 47 :: w)
  let pathAlph := [47, 97, 63] -- '/', 'a', '?'
  let quads := (allWordsOver pathAlph 3).map (fun w => 47 :: w)
  single ++ pairSlash ++ triples ++ quads

def targetVectors : List TargetVector :=
  (curatedTargets ++ exhaustiveTargets).map makeTargetVector

structure RouterSpecDef where
  method : Bytes
  pattern : Bytes
  rateLimiterId : Nat
  deriving Repr

def buildRouterAux (id : Nat) : List RouterSpecDef → List RouteRow → List RouteRow
  | [], acc => acc
  | d :: rest, acc =>
      match registerRoute acc id d.method d.pattern d.rateLimiterId with
      | some acc' => buildRouterAux (id + 1) rest acc'
      | none => buildRouterAux (id + 1) rest acc

def buildRouter (defs : List RouterSpecDef) : List RouteRow :=
  buildRouterAux 0 defs []

def router0Defs : List RouterSpecDef :=
  [ { method := bytesOf "GET", pattern := bytesOf "/{tenant}/v1/items/{number}", rateLimiterId := 1 }
  , { method := bytesOf "POST", pattern := bytesOf "/{tenant}/v1/items/{number}", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/acme/v1/items/{number}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/acme/v1/items/featured", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/{tenant}/v1/{section}/{id}", rateLimiterId := 1 }
  , { method := bytesOf "PUT", pattern := bytesOf "/static/exact", rateLimiterId := 1 }
  , { method := bytesOf "DELETE", pattern := bytesOf "/static/exact", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/", rateLimiterId := 1 }
  , { method := bytesOf "POST", pattern := bytesOf "/multi/{number}/sub/{number}", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/onlyhead/{name}", rateLimiterId := 1 }
  , { method := bytesOf "HEAD", pattern := bytesOf "/onlyhead/{name}", rateLimiterId := 2 }
  , { method := bytesOf "HEAD", pattern := bytesOf "/headfirst/{name}", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/headfirst/{name}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/1/2/3/4/5/6/7/8/9/10/{id}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/1/2/3/4/5/6/7/8/9/10/11/{id}", rateLimiterId := 1 }
  , { method := bytesOf "POST", pattern := bytesOf "/tied/{number}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/tied/{slug}", rateLimiterId := 2 }
  , { method := bytesOf "GET", pattern := bytesOf "/lit/{}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/lit/{unclosed", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/lit/{a}", rateLimiterId := 2 }
  ]

def router1Defs : List RouterSpecDef :=
  [ { method := bytesOf "GET", pattern := bytesOf "/capped", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/capped", rateLimiterId := 2 }
  , { method := bytesOf "POST", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "PUT", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "PATCH", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "DELETE", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "OPTIONS", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "QUERY", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "TRACE", pattern := bytesOf "/capped", rateLimiterId := 0 }
  , { method := bytesOf "CONNECT", pattern := bytesOf "/capped", rateLimiterId := 0 }
  ]

def router2Defs : List RouterSpecDef :=
  [ { method := bytesOf "GET", pattern := bytesOf "/a/b", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/{tenant}/{number}", rateLimiterId := 2 }
  , { method := bytesOf "POST", pattern := bytesOf "/a/{name}", rateLimiterId := 1 }
  , { method := bytesOf "GET", pattern := bytesOf "/{tenant}/b", rateLimiterId := 2 }
  ]

def router0 : List RouteRow := buildRouter router0Defs
def router1 : List RouteRow := buildRouter router1Defs
def router2 : List RouteRow := buildRouter router2Defs

structure RouteVector where
  routerId : Nat
  method : Bytes
  target : Bytes
  result : RouteResult
  deriving Repr

def makeRouteVector (routerId : Nat) (router : List RouteRow) (method target : Bytes) : RouteVector :=
  let segs :=
    match parseRequestTarget target with
    | some p => p.pathParts
    | none => []
  { routerId := routerId
  , method := method
  , target := target
  , result := findRoute router method segs }

def curatedRouteQueries0 : List (Bytes × Bytes) :=
  [ (bytesOf "GET", bytesOf "/")
  , (bytesOf "HEAD", bytesOf "/")
  , (bytesOf "POST", bytesOf "/")
  , (bytesOf "GET", bytesOf "///")
  , (bytesOf "GET", bytesOf "/acme/v1/items/featured")
  , (bytesOf "HEAD", bytesOf "/acme/v1/items/featured")
  , (bytesOf "POST", bytesOf "/acme/v1/items/featured")
  , (bytesOf "GET", bytesOf "/acme/v1/items/42")
  , (bytesOf "HEAD", bytesOf "/acme/v1/items/42")
  , (bytesOf "POST", bytesOf "/acme/v1/items/42")
  , (bytesOf "POST", bytesOf "/acme/v1/items/abc")
  , (bytesOf "GET", bytesOf "/acme/v1/items/abc")
  , (bytesOf "GET", bytesOf "/other/v1/items/42")
  , (bytesOf "HEAD", bytesOf "/other/v1/items/42")
  , (bytesOf "POST", bytesOf "/other/v1/items/42")
  , (bytesOf "DELETE", bytesOf "/other/v1/items/42")
  , (bytesOf "GET", bytesOf "/other/v1/items/abc")
  , (bytesOf "GET", bytesOf "/other/v1/items/")
  , (bytesOf "GET", bytesOf "/other/v1/items")
  , (bytesOf "GET", bytesOf "/other/v1/other/slug")
  , (bytesOf "POST", bytesOf "/other/v1/other/slug")
  , (bytesOf "GET", bytesOf "/123456789012345/v1/items/42")
  , (bytesOf "GET", bytesOf "/1234567890123456/v1/items/42")
  , (bytesOf "GET", bytesOf "/1234567890123456/v1/other/slug")
  , (bytesOf "GET", bytesOf "/abcdefghijklmnopqrstuvwxyz0123456789/v1/items/42")
  , (bytesOf "POST", bytesOf "/abcdefghijklmnopqrstuvwxyz0123456789/v1/other/slug")
  , (bytesOf "GET", bytesOf "/acme/v1/items/0")
  , (bytesOf "GET", bytesOf "/acme/v1/items/-3")
  , (bytesOf "GET", bytesOf "/acme/v1/items/+7")
  , (bytesOf "GET", bytesOf "/acme/v1/items/-0")
  , (bytesOf "GET", bytesOf "/acme/v1/items/+0")
  , (bytesOf "GET", bytesOf "/acme/v1/items/007")
  , (bytesOf "GET", bytesOf "/acme/v1/items/077")
  , (bytesOf "GET", bytesOf "/acme/v1/items/9223372036854775807")
  , (bytesOf "GET", bytesOf "/acme/v1/items/-9223372036854775808")
  , (bytesOf "GET", bytesOf "/acme/v1/items/9223372036854775808")
  , (bytesOf "GET", bytesOf "/acme/v1/items/-9223372036854775809")
  , (bytesOf "GET", bytesOf "/acme/v1/items/99999999999999999999")
  , (bytesOf "GET", bytesOf "/acme/v1/items/0x10")
  , (bytesOf "GET", bytesOf "/acme/v1/items/0b10")
  , (bytesOf "GET", bytesOf "/acme/v1/items/0o10")
  , (bytesOf "GET", bytesOf "/acme/v1/items/+")
  , (bytesOf "GET", bytesOf "/acme/v1/items/-")
  , (bytesOf "GET", bytesOf "/acme/v1/items/+-1")
  , (bytesOf "GET", bytesOf "/acme/v1/items/1a")
  , (bytesOf "POST", bytesOf "/multi/7/sub/42")
  , (bytesOf "POST", bytesOf "/multi/abc/sub/42")
  , (bytesOf "POST", bytesOf "/multi/abc/sub/def")
  , (bytesOf "POST", bytesOf "/multi/7/sub/def")
  , (bytesOf "GET", bytesOf "/multi/7/sub/42")
  , (bytesOf "PUT", bytesOf "/static/exact")
  , (bytesOf "DELETE", bytesOf "/static/exact")
  , (bytesOf "GET", bytesOf "/static/exact")
  , (bytesOf "HEAD", bytesOf "/static/exact")
  , (bytesOf "GET", bytesOf "/onlyhead/alpha")
  , (bytesOf "HEAD", bytesOf "/onlyhead/alpha")
  , (bytesOf "HEAD", bytesOf "/headfirst/alpha")
  , (bytesOf "GET", bytesOf "/headfirst/alpha")
  , (bytesOf "GET", bytesOf "/1/2/3/4/5/6/7/8/9/10/eleven")
  , (bytesOf "GET", bytesOf "/1/2/3/4/5/6/7/8/9/10/11/twelve")
  , (bytesOf "GET", bytesOf "/tied/abc")
  , (bytesOf "POST", bytesOf "/tied/abc")
  , (bytesOf "GET", bytesOf "/lit/{}")
  , (bytesOf "GET", bytesOf "/lit/anything")
  , (bytesOf "GET", bytesOf "/lit/{unclosed")
  , (bytesOf "GET", bytesOf "/lit/other")
  , (bytesOf "GET", bytesOf "/lit/x")
  , (bytesOf "GET", bytesOf "/unknown/path")
  , (bytesOf "GET", bytesOf "//acme/v1/items/42")
  , (bytesOf "GET", bytesOf "/acme/v1/items/42?ignored=yes")
  ]

def curatedRouteQueries1 : List (Bytes × Bytes) :=
  [ (bytesOf "GET", bytesOf "/capped")
  , (bytesOf "HEAD", bytesOf "/capped")
  , (bytesOf "CONNECT", bytesOf "/capped")
  , (bytesOf "MKCOL", bytesOf "/capped")
  , (bytesOf "GET", bytesOf "/uncapped")
  ]

def exhaustiveRouteQueries2 : List (Bytes × Bytes) :=
  let methods := [bytesOf "GET", bytesOf "HEAD", bytesOf "POST", bytesOf "PUT"]
  let seg1s := [bytesOf "a", bytesOf "x", bytesOf "1234567890123456", bytesOf "abcdefghijklmnopqrstuvwxyz0123456789"]
  let seg2s := [bytesOf "b", bytesOf "42", bytesOf "abc", bytesOf "-3"]
  methods.flatMap fun m =>
    seg1s.flatMap fun s1 =>
      seg2s.map fun s2 =>
        (m, [slashByte] ++ s1 ++ [slashByte] ++ s2)

def routeVectors : List RouteVector :=
  (curatedRouteQueries0.map (fun (m, t) => makeRouteVector 0 router0 m t)) ++
  (curatedRouteQueries1.map (fun (m, t) => makeRouteVector 1 router1 m t)) ++
  (exhaustiveRouteQueries2.map (fun (m, t) => makeRouteVector 2 router2 m t))

/-! ## 5. Generated C3 Conformance Test -/

private def padStrings (xs : List Bytes) (n : Nat) : List Bytes :=
  xs ++ List.replicate (n - xs.length) []

private def padRouteValues (xs : List RouteValue) (n : Nat) : List RouteValue :=
  xs ++ List.replicate (n - xs.length) { name := [], value := [] }

private def renderStringArray (xs : List Bytes) (n : Nat) : String :=
  "{ " ++ String.intercalate ", " ((padStrings xs n).map c3Bytes) ++ " }"

private def renderSplitVector (v : SplitVector) : String :=
  "\t{\n" ++
  "\t\t.path = " ++ c3Bytes v.path ++ ",\n" ++
  "\t\t.expected_ok = " ++ c3Bool v.expectedOk ++ ",\n" ++
  "\t\t.expected_count = " ++ toString v.expectedSegments.length ++ ",\n" ++
  "\t\t.expected_segments = " ++ renderStringArray v.expectedSegments maxPathPartCount ++ ",\n" ++
  "\t}"

private def renderTargetVector (v : TargetVector) : String :=
  "\t{\n" ++
  "\t\t.target = " ++ c3Bytes v.target ++ ",\n" ++
  "\t\t.expected_ok = " ++ c3Bool v.expectedOk ++ ",\n" ++
  "\t\t.expected_target_path = " ++ c3Bytes v.expectedTargetPath ++ ",\n" ++
  "\t\t.expected_query_string = " ++ c3Bytes v.expectedQueryString ++ ",\n" ++
  "\t\t.expected_part_count = " ++ toString v.expectedParts.length ++ ",\n" ++
  "\t\t.expected_parts = " ++ renderStringArray v.expectedParts maxPathPartCount ++ ",\n" ++
  "\t}"

private def renderRouteDef (d : RouterSpecDef) : String :=
  "\t{ .method = " ++ c3Bytes d.method ++ ", .pattern = " ++ c3Bytes d.pattern ++
  ", .rate_limiter_id = " ++ toString d.rateLimiterId ++ " }"

private def renderRouteKind : RouteMatchKind → String
  | .FOUND => "RouteMatchKind.FOUND"
  | .METHOD_NOT_ALLOWED => "RouteMatchKind.METHOD_NOT_ALLOWED"
  | .NOT_FOUND => "RouteMatchKind.NOT_FOUND"

private def renderRouteValueExpect (rv : RouteValue) : String :=
  "{ .name = " ++ c3Bytes rv.name ++ ", .value = " ++ c3Bytes rv.value ++ " }"

private def renderRouteValueArray (rvs : List RouteValue) : String :=
  "{ " ++ String.intercalate ", " ((padRouteValues rvs maxPathPartCount).map renderRouteValueExpect) ++ " }"

private def renderRouteVector (v : RouteVector) : String :=
  let r := v.result
  let handlerId : Int :=
    match r.chosenRow with
    | some row => Int.ofNat row.rowId
    | none => -1
  let (hasNum, numVal) : Bool × Int :=
    match r.slots.pathNumber with
    | some n => (true, n)
    | none => (false, 0)
  let (hasFail, failIdx, failSeg) : Bool × Nat × Bytes :=
    match r.slots.failureParamIdx, r.slots.failureSegment with
    | some i, some s => (true, i, s)
    | _, _ => (false, 0, [])
  "\t{\n" ++
  "\t\t.router_id = " ++ toString v.routerId ++ ",\n" ++
  "\t\t.method = " ++ c3Bytes v.method ++ ",\n" ++
  "\t\t.target = " ++ c3Bytes v.target ++ ",\n" ++
  "\t\t.expected_kind = " ++ renderRouteKind r.kind ++ ",\n" ++
  "\t\t.expected_handler_id = " ++ toString handlerId ++ ",\n" ++
  "\t\t.expected_rate_limiter_id = " ++ toString r.rateLimiterId ++ ",\n" ++
  "\t\t.expected_has_path_number = " ++ c3Bool hasNum ++ ",\n" ++
  "\t\t.expected_path_number = " ++ c3Long numVal ++ ",\n" ++
  "\t\t.expected_has_failure = " ++ c3Bool hasFail ++ ",\n" ++
  "\t\t.expected_failure_param_index = " ++ toString failIdx ++ ",\n" ++
  "\t\t.expected_failure_segment = " ++ c3Bytes failSeg ++ ",\n" ++
  "\t\t.expected_allowed_count = " ++ toString r.allowedMethods.length ++ ",\n" ++
  "\t\t.expected_allowed_methods = " ++ renderStringArray r.allowedMethods maxAllowedMethods ++ ",\n" ++
  "\t\t.expected_route_value_count = " ++ toString r.routeValues.length ++ ",\n" ++
  "\t\t.expected_route_values = " ++ renderRouteValueArray r.routeValues ++ ",\n" ++
  "\t}"

private def renderHandlers (n : Nat) : String :=
  let fns := (List.range n).map fun i =>
    "fn void lean_target_and_route_handler_" ++ toString i ++
    "(Request* request, HttpResponse* response, void* context)\n" ++
    "{\n\t(void)request;\n\t(void)response;\n\t(void)context;\n}\n"
  let cases := (List.range n).map fun i =>
    "\t\tcase " ++ toString i ++ ":\n\t\t\treturn &lean_target_and_route_handler_" ++ toString i ++ ";"
  String.intercalate "\n" fns ++ "\n" ++
  "fn RouteHandler lean_target_and_route_get_handler(int handler_id)\n{\n" ++
  "\tswitch (handler_id)\n\t{\n" ++
  String.intercalate "\n" cases ++ "\n" ++
  "\t\tdefault:\n\t\t\treturn null;\n\t}\n}\n"

private def c3Source : String :=
  let svs := splitVectors
  let tvs := targetVectors
  let rvs := routeVectors
  let maxHandlers := max (max router0Defs.length router1Defs.length) router2Defs.length
  "module foundation::http;\n\n" ++
  "const int LEAN_TARGET_AND_ROUTE_MAX_SEGS = 12;\n" ++
  "const int LEAN_TARGET_AND_ROUTE_MAX_ALLOWED = 8;\n\n" ++
  "struct LeanTargetAndRouteSplitVector\n{\n" ++
  "\tString path;\n\tbool expected_ok;\n\tint expected_count;\n" ++
  "\tString[LEAN_TARGET_AND_ROUTE_MAX_SEGS] expected_segments;\n}\n\n" ++
  "struct LeanTargetAndRouteTargetVector\n{\n" ++
  "\tString target;\n\tbool expected_ok;\n\tString expected_target_path;\n" ++
  "\tString expected_query_string;\n\tint expected_part_count;\n" ++
  "\tString[LEAN_TARGET_AND_ROUTE_MAX_SEGS] expected_parts;\n}\n\n" ++
  "struct LeanTargetAndRouteRouteDef\n{\n" ++
  "\tString method;\n\tString pattern;\n\tint rate_limiter_id;\n}\n\n" ++
  "struct LeanTargetAndRouteRouteValueExpect\n{\n" ++
  "\tString name;\n\tString value;\n}\n\n" ++
  "struct LeanTargetAndRouteRouteVector\n{\n" ++
  "\tint router_id;\n\tString method;\n\tString target;\n" ++
  "\tRouteMatchKind expected_kind;\n\tint expected_handler_id;\n\tint expected_rate_limiter_id;\n" ++
  "\tbool expected_has_path_number;\n\tlong expected_path_number;\n" ++
  "\tbool expected_has_failure;\n\tint expected_failure_param_index;\n\tString expected_failure_segment;\n" ++
  "\tint expected_allowed_count;\n\tString[LEAN_TARGET_AND_ROUTE_MAX_ALLOWED] expected_allowed_methods;\n" ++
  "\tint expected_route_value_count;\n" ++
  "\tLeanTargetAndRouteRouteValueExpect[LEAN_TARGET_AND_ROUTE_MAX_SEGS] expected_route_values;\n}\n\n" ++
  "RateLimiter lean_target_and_route_rl_1;\n" ++
  "RateLimiter lean_target_and_route_rl_2;\n\n" ++
  "fn RateLimiter* lean_target_and_route_get_rate_limiter(int rate_limiter_id)\n{\n" ++
  "\tswitch (rate_limiter_id)\n\t{\n" ++
  "\t\tcase 1:\n\t\t\treturn &lean_target_and_route_rl_1;\n" ++
  "\t\tcase 2:\n\t\t\treturn &lean_target_and_route_rl_2;\n" ++
  "\t\tdefault:\n\t\t\treturn null;\n\t}\n}\n\n" ++
  renderHandlers maxHandlers ++ "\n" ++
  "LeanTargetAndRouteSplitVector[" ++ toString svs.length ++ "] lean_target_and_route_split_vectors = {\n" ++
  String.intercalate ",\n" (svs.map renderSplitVector) ++ "\n};\n\n" ++
  "LeanTargetAndRouteTargetVector[" ++ toString tvs.length ++ "] lean_target_and_route_target_vectors = {\n" ++
  String.intercalate ",\n" (tvs.map renderTargetVector) ++ "\n};\n\n" ++
  "LeanTargetAndRouteRouteDef[" ++ toString router0Defs.length ++ "] lean_target_and_route_router_0_defs = {\n" ++
  String.intercalate ",\n" (router0Defs.map renderRouteDef) ++ "\n};\n\n" ++
  "LeanTargetAndRouteRouteDef[" ++ toString router1Defs.length ++ "] lean_target_and_route_router_1_defs = {\n" ++
  String.intercalate ",\n" (router1Defs.map renderRouteDef) ++ "\n};\n\n" ++
  "LeanTargetAndRouteRouteDef[" ++ toString router2Defs.length ++ "] lean_target_and_route_router_2_defs = {\n" ++
  String.intercalate ",\n" (router2Defs.map renderRouteDef) ++ "\n};\n\n" ++
  "LeanTargetAndRouteRouteVector[" ++ toString rvs.length ++ "] lean_target_and_route_route_vectors = {\n" ++
  String.intercalate ",\n" (rvs.map renderRouteVector) ++ "\n};\n\n" ++
  "fn Router* lean_target_and_route_build_router(LeanTargetAndRouteRouteDef[] defs)\n{\n" ++
  "\tRouter* router = create_the_router();\n" ++
  "\tforeach (idx, route_def : defs)\n\t{\n" ++
  "\t\tassert(register_on_the_router(router, route_def.method, route_def.pattern, lean_target_and_route_get_handler((int)idx), lean_target_and_route_get_rate_limiter(route_def.rate_limiter_id)), \"route %d failed to register\", (int)idx);\n" ++
  "\t}\n" ++
  "\treturn router;\n}\n\n" ++
  "fn void lean_target_and_route_split_conformance() @test\n{\n" ++
  "\tforeach (vec_idx, vec : lean_target_and_route_split_vectors)\n\t{\n" ++
  "\t\tString[LEAN_TARGET_AND_ROUTE_MAX_SEGS] segments;\n" ++
  "\t\tint? split_count = split_the_path_into_segments(vec.path, segments[0..]);\n" ++
  "\t\tif (try count = split_count)\n\t\t{\n" ++
  "\t\t\tassert(vec.expected_ok, \"split vector %d: expected rejection\", (int)vec_idx);\n" ++
  "\t\t\tassert(count == vec.expected_count, \"split vector %d: count mismatch\", (int)vec_idx);\n" ++
  "\t\t\tforeach (seg_idx, expected_seg : vec.expected_segments[:vec.expected_count])\n\t\t\t{\n" ++
  "\t\t\t\tassert(segments[seg_idx] == expected_seg, \"split vector %d: segment mismatch\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t\telse\n\t\t{\n" ++
  "\t\t\tassert(!vec.expected_ok, \"split vector %d: expected acceptance\", (int)vec_idx);\n" ++
  "\t\t}\n" ++
  "\t}\n}\n\n" ++
  "fn void lean_target_and_route_target_conformance() @test\n{\n" ++
  "\tforeach (vec_idx, vec : lean_target_and_route_target_vectors)\n\t{\n" ++
  "\t\tRequest request = { .method = \"GET\", .http_version = HttpVersion.HTTP_1_1 };\n" ++
  "\t\tbool ok = parse_the_request_target(&request, vec.target);\n" ++
  "\t\tassert(ok == vec.expected_ok, \"target vector %d: ok mismatch\", (int)vec_idx);\n" ++
  "\t\tif (ok)\n\t\t{\n" ++
  "\t\t\tassert(request.target_path == vec.expected_target_path, \"target vector %d: path mismatch\", (int)vec_idx);\n" ++
  "\t\t\tassert(request.query_string == vec.expected_query_string, \"target vector %d: query mismatch\", (int)vec_idx);\n" ++
  "\t\t\tassert(request.path_part_count == vec.expected_part_count, \"target vector %d: part count mismatch\", (int)vec_idx);\n" ++
  "\t\t\tforeach (part_idx, expected_part : vec.expected_parts[:vec.expected_part_count])\n\t\t\t{\n" ++
  "\t\t\t\tassert(request.path_parts[part_idx] == expected_part, \"target vector %d: part mismatch\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t}\n}\n\n" ++
  "fn void lean_target_and_route_router_conformance() @test\n{\n" ++
  "\t@pool()\n\t{\n" ++
  "\t\tRouter* router_0 = lean_target_and_route_build_router(lean_target_and_route_router_0_defs[0..]);\n" ++
  "\t\tdefer dispose_the_router(router_0);\n" ++
  "\t\tRouter* router_1 = lean_target_and_route_build_router(lean_target_and_route_router_1_defs[0..]);\n" ++
  "\t\tdefer dispose_the_router(router_1);\n" ++
  "\t\tRouter* router_2 = lean_target_and_route_build_router(lean_target_and_route_router_2_defs[0..]);\n" ++
  "\t\tdefer dispose_the_router(router_2);\n" ++
  "\t\tforeach (vec_idx, vec : lean_target_and_route_route_vectors)\n\t\t{\n" ++
  "\t\t\tRouter* router = null;\n" ++
  "\t\t\tswitch (vec.router_id)\n\t\t\t{\n" ++
  "\t\t\t\tcase 0:\n\t\t\t\t\trouter = router_0;\n" ++
  "\t\t\t\tcase 1:\n\t\t\t\t\trouter = router_1;\n" ++
  "\t\t\t\tdefault:\n\t\t\t\t\trouter = router_2;\n" ++
  "\t\t\t}\n" ++
  "\t\t\tRequest request = { .method = vec.method, .http_version = HttpVersion.HTTP_1_1 };\n" ++
  "\t\t\tassert(parse_the_request_target(&request, vec.target), \"route vector %d: target parse failed\", (int)vec_idx);\n" ++
  "\t\t\tRouteMatch match;\n" ++
  "\t\t\tRouteHandler returned_handler = find_the_route_for_the_request(router, &request, &match);\n" ++
  "\t\t\tRouteHandler expected_handler = lean_target_and_route_get_handler(vec.expected_handler_id);\n" ++
  "\t\t\tRateLimiter* expected_rl = lean_target_and_route_get_rate_limiter(vec.expected_rate_limiter_id);\n" ++
  "\t\t\tassert(match.kind == vec.expected_kind, \"route vector %d: kind mismatch\", (int)vec_idx);\n" ++
  "\t\t\tassert(returned_handler == expected_handler, \"route vector %d: returned handler mismatch\", (int)vec_idx);\n" ++
  "\t\t\tassert(match.handler_function == expected_handler, \"route vector %d: match handler mismatch\", (int)vec_idx);\n" ++
  "\t\t\tassert(match.rate_limiter == expected_rl, \"route vector %d: rate limiter mismatch\", (int)vec_idx);\n" ++
  "\t\t\tif (vec.expected_has_path_number)\n\t\t\t{\n" ++
  "\t\t\t\tassert(match.path_number != null, \"route vector %d: expected path_number\", (int)vec_idx);\n" ++
  "\t\t\t\tassert(*match.path_number == vec.expected_path_number, \"route vector %d: path_number mismatch\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\telse\n\t\t\t{\n" ++
  "\t\t\t\tassert(match.path_number == null, \"route vector %d: expected null path_number\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\tif (vec.expected_has_failure)\n\t\t\t{\n" ++
  "\t\t\t\tassert(match.path_number_parse_failure_parameter_index != null, \"route vector %d: expected failure index\", (int)vec_idx);\n" ++
  "\t\t\t\tassert(match.path_number_parse_failure_segment != null, \"route vector %d: expected failure segment\", (int)vec_idx);\n" ++
  "\t\t\t\tassert(*match.path_number_parse_failure_parameter_index == vec.expected_failure_param_index, \"route vector %d: failure index mismatch\", (int)vec_idx);\n" ++
  "\t\t\t\tassert(*match.path_number_parse_failure_segment == vec.expected_failure_segment, \"route vector %d: failure segment mismatch\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\telse\n\t\t\t{\n" ++
  "\t\t\t\tassert(match.path_number_parse_failure_parameter_index == null, \"route vector %d: expected null failure index\", (int)vec_idx);\n" ++
  "\t\t\t\tassert(match.path_number_parse_failure_segment == null, \"route vector %d: expected null failure segment\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\tassert(match.allowed_method_count == vec.expected_allowed_count, \"route vector %d: allowed count mismatch\", (int)vec_idx);\n" ++
  "\t\t\tforeach (m_idx, expected_m : vec.expected_allowed_methods[:vec.expected_allowed_count])\n\t\t\t{\n" ++
  "\t\t\t\tassert(match.allowed_methods[m_idx] == expected_m, \"route vector %d: allowed method mismatch\", (int)vec_idx);\n" ++
  "\t\t\t}\n" ++
  "\t\t\tif (vec.expected_kind == RouteMatchKind.FOUND)\n\t\t\t{\n" ++
  "\t\t\t\tassert(request.route_value_count == vec.expected_route_value_count, \"route vector %d: route value count mismatch\", (int)vec_idx);\n" ++
  "\t\t\t\tforeach (rv_idx, expected_rv : vec.expected_route_values[:vec.expected_route_value_count])\n\t\t\t\t{\n" ++
  "\t\t\t\t\tassert(request.route_value_slots[rv_idx].name == expected_rv.name, \"route vector %d: route value name mismatch\", (int)vec_idx);\n" ++
  "\t\t\t\t\tassert(request.route_value_slots[rv_idx].value == expected_rv.value, \"route vector %d: route value text mismatch\", (int)vec_idx);\n" ++
  "\t\t\t\t}\n" ++
  "\t\t\t}\n" ++
  "\t\t}\n" ++
  "\t};\n}\n"

def generated : List (String × String) :=
  [("lean_targetandroute_conformance_test.c3", c3Source)]

end HttpServerSpec.TargetAndRoute
