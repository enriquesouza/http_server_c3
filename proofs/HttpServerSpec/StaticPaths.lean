import HttpServerSpec.Emit

namespace HttpServerSpec.StaticPaths

open HttpServerSpec.Emit

/-!
# Formal Specification & Model for `src/static_files.c3`

Modeled C3 functions:
1. `check_if_the_url_prefix_is_valid`
2. `create_the_static_files` (acceptance rule)
3. `check_if_the_static_files_serve_the_path`
4. `check_if_the_segment_is_safe_to_serve`
5. `build_the_static_file_path`
6. `find_the_static_content_type`

The URL prefix is a parameter of every model and every guarantee about
`build_the_static_file_path` is stated for an arbitrary URL prefix: the
root-escape properties hold for every prefix accepted by
`check_if_the_url_prefix_is_valid`, and every other prefix is refused.
-/

/-! ## 1. Executable Model -/

-- Recognized extensions
def extJpg  : List UInt8 := [46, 106, 112, 103]
def extJpeg : List UInt8 := [46, 106, 112, 101, 103]
def extPng  : List UInt8 := [46, 112, 110, 103]
def extWebp : List UInt8 := [46, 119, 101, 98, 112]
def extGif  : List UInt8 := [46, 103, 105, 102]
def extAvif : List UInt8 := [46, 97, 118, 105, 102]
def extSvg  : List UInt8 := [46, 115, 118, 103]

-- Output MIME types
def mimeJpeg  : List UInt8 := [105, 109, 97, 103, 101, 47, 106, 112, 101, 103]
def mimePng   : List UInt8 := [105, 109, 97, 103, 101, 47, 112, 110, 103]
def mimeWebp  : List UInt8 := [105, 109, 97, 103, 101, 47, 119, 101, 98, 112]
def mimeGif   : List UInt8 := [105, 109, 97, 103, 101, 47, 103, 105, 102]
def mimeAvif  : List UInt8 := [105, 109, 97, 103, 101, 47, 97, 118, 105, 102]
def mimeSvg   : List UInt8 := [105, 109, 97, 103, 101, 47, 115, 118, 103, 43, 120, 109, 108]
def mimeOctet : List UInt8 := [97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 47, 111, 99, 116, 101, 116, 45, 115, 116, 114, 101, 97, 109]

def staticMaximumPathByteCount : Int := 1024

def int64Min : Int := -9223372036854775808

def int64Max : Int := 9223372036854775807

def fitsInt64 (x : Int) : Prop :=
  int64Min ≤ x ∧ x ≤ int64Max

def isCntrlByte (b : UInt8) : Bool :=
  b.toNat < 32 || b.toNat == 127

def isBadSegmentByte (b : UInt8) : Bool :=
  isCntrlByte b || b == 37 || b == 92

def checkSegmentLoop : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if isBadSegmentByte b then false
    else checkSegmentLoop rest

def checkIfSegmentIsSafeToServe (segment : List UInt8) : Bool :=
  match segment with
  | [] => false
  | b :: _ =>
    if b == 46 then false
    else checkSegmentLoop segment

def startsWithBytes (xs pfx : List UInt8) : Bool :=
  pfx.length ≤ xs.length && xs.take pfx.length == pfx

def endsWithBytes (xs sfx : List UInt8) : Bool :=
  sfx.length ≤ xs.length && xs.drop (xs.length - sfx.length) == sfx

def trimRightSlash (xs : List UInt8) : List UInt8 :=
  (xs.reverse.dropWhile (· == 47)).reverse

def splitSlashAux (acc : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [acc.reverse]
  | b :: rest =>
    if b == 47 then acc.reverse :: splitSlashAux [] rest
    else splitSlashAux (b :: acc) rest

def splitSlash (xs : List UInt8) : List (List UInt8) :=
  splitSlashAux [] xs

def checkAllSegmentsSafe : List (List UInt8) → Bool
  | [] => true
  | seg :: rest =>
    if checkIfSegmentIsSafeToServe seg then checkAllSegmentsSafe rest
    else false

def validUrlPrefix (urlPrefix : List UInt8) : Bool :=
  decide (0 < urlPrefix.length) && startsWithBytes urlPrefix [47] && endsWithBytes urlPrefix [47]

def createTheStaticFilesAccepts (urlPrefix root : List UInt8) : Bool :=
  validUrlPrefix urlPrefix && !(trimRightSlash root).isEmpty

def staticFilesServeThePath (urlPrefix targetPath : List UInt8) : Bool :=
  startsWithBytes targetPath urlPrefix

def buildTheStaticFilePath (urlPrefix root targetPath : List UInt8) : Option (List UInt8) :=
  let canonicalRoot := trimRightSlash root
  if !validUrlPrefix urlPrefix || canonicalRoot.isEmpty || !startsWithBytes targetPath urlPrefix then none
  else
    let relativePath := targetPath.drop urlPrefix.length
    let rootLen : Int := (root.length : Int)
    let relLen : Int := (relativePath.length : Int)
    if relLen == 0 || rootLen + 1 + relLen + 4 > staticMaximumPathByteCount then none
    else if !checkAllSegmentsSafe (splitSlash relativePath) then none
    else some (canonicalRoot ++ [47] ++ relativePath)

def findTheStaticContentType (filePath : List UInt8) : List UInt8 :=
  if endsWithBytes filePath extJpg || endsWithBytes filePath extJpeg then
    mimeJpeg
  else if endsWithBytes filePath extPng then
    mimePng
  else if endsWithBytes filePath extWebp then
    mimeWebp
  else if endsWithBytes filePath extGif then
    mimeGif
  else if endsWithBytes filePath extAvif then
    mimeAvif
  else if endsWithBytes filePath extSvg then
    mimeSvg
  else
    mimeOctet

/-! ## 2. Declarative Specifications -/

def unsafeByteProp (b : UInt8) : Prop :=
  b.toNat < 32 ∨ b.toNat = 127 ∨ b = 37 ∨ b = 92

def specSafeSegment (segment : List UInt8) : Prop :=
  segment ≠ [] ∧
  segment.head? ≠ some 46 ∧
  ∀ b ∈ segment, ¬unsafeByteProp b

def specValidRelativePath (rel : List UInt8) : Prop :=
  rel ≠ [] ∧
  rel.head? ≠ some 47 ∧
  rel.getLast? ≠ some 47 ∧
  rel.head? ≠ some 46 ∧
  (∀ i, i + 1 < rel.length → ¬(rel[i]? = some 47 ∧ rel[i + 1]? = some 47)) ∧
  (∀ i, i + 1 < rel.length → ¬(rel[i]? = some 47 ∧ rel[i + 1]? = some 46)) ∧
  (∀ b ∈ rel, ¬unsafeByteProp b)

def specValidUrlPrefix (urlPrefix : List UInt8) : Prop :=
  urlPrefix ≠ [] ∧
  (∃ rest, urlPrefix = 47 :: rest) ∧
  (∃ pfx, urlPrefix = pfx ++ [47])

def specBuiltStaticPath (urlPrefix root targetPath built : List UInt8) : Prop :=
  specValidUrlPrefix urlPrefix ∧
  ∃ rel,
    targetPath = urlPrefix ++ rel ∧
    specValidRelativePath rel ∧
    (root.length : Int) + 1 + (rel.length : Int) + 4 ≤ staticMaximumPathByteCount ∧
    built = trimRightSlash root ++ [47] ++ rel ∧
    trimRightSlash root ≠ []

def hasSuffixProp (xs sfx : List UInt8) : Prop :=
  ∃ pfx, xs = pfx ++ sfx

def knownStaticSuffixes : List (List UInt8) :=
  [ extJpg, extJpeg, extPng, extWebp, extGif, extAvif, extSvg ]

def allowedMimeTypes : List (List UInt8) :=
  [ mimeJpeg, mimePng, mimeWebp, mimeGif, mimeAvif, mimeSvg, mimeOctet ]

def specContentType (filePath mime : List UInt8) : Prop :=
  ((hasSuffixProp filePath extJpg ∨ hasSuffixProp filePath extJpeg) ∧ mime = mimeJpeg) ∨
  (hasSuffixProp filePath extPng ∧ mime = mimePng) ∨
  (hasSuffixProp filePath extWebp ∧ mime = mimeWebp) ∨
  (hasSuffixProp filePath extGif ∧ mime = mimeGif) ∨
  (hasSuffixProp filePath extAvif ∧ mime = mimeAvif) ∨
  (hasSuffixProp filePath extSvg ∧ mime = mimeSvg) ∨
  ((∀ sfx ∈ knownStaticSuffixes, ¬hasSuffixProp filePath sfx) ∧ mime = mimeOctet)

/-! ## 3. Theorems & Proofs -/

private theorem isBadSegmentByte_iff (b : UInt8) :
    isBadSegmentByte b = true ↔ unsafeByteProp b := by
  simp only [isBadSegmentByte, isCntrlByte, unsafeByteProp, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem not_unsafeByte_slash : ¬unsafeByteProp 47 := by
  intro h
  rcases h with h | h | h | h <;> simp at h

private theorem checkSegmentLoop_iff (xs : List UInt8) :
    checkSegmentLoop xs = true ↔ ∀ b ∈ xs, ¬unsafeByteProp b := by
  induction xs with
  | nil => simp [checkSegmentLoop]
  | cons b rest ih =>
    simp only [checkSegmentLoop, List.mem_cons, forall_eq_or_imp]
    cases hb : isBadSegmentByte b
    · have hnb : ¬unsafeByteProp b := by
        intro hu
        have : isBadSegmentByte b = true := (isBadSegmentByte_iff b).mpr hu
        rw [hb] at this
        contradiction
      simp [ih, hnb]
    · have hu : unsafeByteProp b := (isBadSegmentByte_iff b).mp hb
      simp [hu]

theorem checkSegment_iff_specSafeSegment (segment : List UInt8) :
    checkIfSegmentIsSafeToServe segment = true ↔ specSafeSegment segment := by
  cases segment with
  | nil =>
    simp [checkIfSegmentIsSafeToServe, specSafeSegment]
  | cons b rest =>
    simp only [checkIfSegmentIsSafeToServe, specSafeSegment, List.head?_cons, Option.some.injEq, ne_eq,
      not_false_eq_true, List.cons_ne_nil, true_and]
    by_cases hdot : b = 46
    · subst hdot
      simp
    · have hbeq : (b == 46) = false := beq_false_of_ne hdot
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, checkSegmentLoop_iff, hdot, not_false_eq_true, true_and]

theorem checkSegment_rejects_empty_and_dot_prefixes :
    checkIfSegmentIsSafeToServe [] = false ∧
    checkIfSegmentIsSafeToServe [46] = false ∧
    checkIfSegmentIsSafeToServe [46, 46] = false ∧
    ∀ rest, checkIfSegmentIsSafeToServe (46 :: rest) = false := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro rest
  simp [checkIfSegmentIsSafeToServe]

theorem checkSegment_rejects_attack_byte (segment : List UInt8) (b : UInt8)
    (hmem : b ∈ segment) (hbad : unsafeByteProp b) :
    checkIfSegmentIsSafeToServe segment = false := by
  cases h : checkIfSegmentIsSafeToServe segment
  · rfl
  · have hspec := (checkSegment_iff_specSafeSegment segment).mp h
    exact absurd hbad (hspec.2.2 b hmem)

theorem checkSegment_safe_length_pos (segment : List UInt8)
    (hsafe : checkIfSegmentIsSafeToServe segment = true) :
    1 ≤ segment.length := by
  have hne : segment ≠ [] := ((checkSegment_iff_specSafeSegment segment).mp hsafe).1
  cases segment with
  | nil => contradiction
  | cons _ _ => simp

private theorem startsWithBytes_iff_exists (xs pfx : List UInt8) :
    startsWithBytes xs pfx = true ↔ ∃ rest, xs = pfx ++ rest := by
  simp only [startsWithBytes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨xs.drop pfx.length, ?_⟩
    have hsplit := List.take_append_drop pfx.length xs
    rw [htake] at hsplit
    exact hsplit.symm
  · rintro ⟨rest, rfl⟩
    refine ⟨by simp, by simp⟩

private theorem endsWithBytes_iff_hasSuffixProp (xs sfx : List UInt8) :
    endsWithBytes xs sfx = true ↔ hasSuffixProp xs sfx := by
  simp only [endsWithBytes, hasSuffixProp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨_, hdrop⟩
    refine ⟨xs.take (xs.length - sfx.length), ?_⟩
    have hsplit := List.take_append_drop (xs.length - sfx.length) xs
    rw [hdrop] at hsplit
    exact hsplit.symm
  · rintro ⟨pfx, rfl⟩
    refine ⟨by simp, by simp⟩

theorem validUrlPrefix_iff_spec (urlPrefix : List UInt8) :
    validUrlPrefix urlPrefix = true ↔ specValidUrlPrefix urlPrefix := by
  unfold validUrlPrefix specValidUrlPrefix
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, startsWithBytes_iff_exists,
    endsWithBytes_iff_hasSuffixProp]
  unfold hasSuffixProp
  constructor
  · rintro ⟨⟨hlen, rest, hrest⟩, hsfx⟩
    refine ⟨fun h => by simp [h] at hlen, ⟨rest, by simpa using hrest⟩, hsfx⟩
  · rintro ⟨hne, ⟨rest, hrest⟩, hsfx⟩
    refine ⟨⟨?_, rest, by simpa using hrest⟩, hsfx⟩
    cases urlPrefix with
    | nil => exact absurd rfl hne
    | cons _ _ => simp

private theorem length_dropWhile_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.dropWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.dropWhile]
    cases p x
    · simp
    · simp only [List.length_cons]
      omega

private theorem trimRightSlash_length_le (xs : List UInt8) :
    (trimRightSlash xs).length ≤ xs.length := by
  unfold trimRightSlash
  rw [List.length_reverse]
  have hle := length_dropWhile_le (fun x => x == 47) xs.reverse
  rw [List.length_reverse] at hle
  exact hle

private theorem head?_reverse_append_singleton {α : Type} (xs : List α) (b : α) :
    (xs.reverse ++ [b]).head? = if xs = [] then some b else xs.reverse.head? := by
  cases hrev : xs.reverse with
  | nil =>
    have hxs : xs = [] := by
      have := congrArg List.reverse hrev
      simpa using this
    subst hxs
    rfl
  | cons y ys =>
    have hne : xs ≠ [] := by
      intro hxs
      subst hxs
      simp at hrev
    simp [hne]

private theorem getLast?_cons {α : Type} (b : α) (rest : List α) :
    (b :: rest).getLast? = if rest = [] then some b else rest.getLast? := by
  cases rest <;> simp

private theorem adj_cons (b x y : UInt8) (rest : List UInt8) :
    (∀ i, i + 1 < (b :: rest).length → ¬((b :: rest)[i]? = some x ∧ (b :: rest)[i + 1]? = some y)) ↔
    (¬(b = x ∧ rest.head? = some y) ∧
     ∀ i, i + 1 < rest.length → ¬(rest[i]? = some x ∧ rest[i + 1]? = some y)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hhead⟩
      cases rest with
      | nil => simp at hhead
      | cons c cs =>
        have h0 := h 0 (by simp)
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ] at h0
        simp only [List.head?_cons] at hhead
        exact h0 ⟨trivial, hhead⟩
    · intro i hi hpair
      have h1 := h (i + 1) (by simp; omega)
      simp only [List.getElem?_cons_succ] at h1
      exact h1 hpair
  · rintro ⟨hhead, htail⟩ i hi
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons c cs =>
        rintro ⟨hb, hc⟩
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hc
        exact hhead ⟨hb, hc⟩
    | succ j =>
      exact htail j (by simp at hi; omega)

def validRemainingAfterAcc (acc rel : List UInt8) : Prop :=
  (∀ b ∈ acc, ¬unsafeByteProp b) ∧
  (acc = [] → rel ≠ [] ∧ rel.head? ≠ some 47 ∧ rel.head? ≠ some 46) ∧
  (acc ≠ [] → acc.reverse.head? ≠ some 46) ∧
  (rel ≠ [] → rel.getLast? ≠ some 47) ∧
  (∀ i, i + 1 < rel.length → ¬(rel[i]? = some 47 ∧ rel[i + 1]? = some 47)) ∧
  (∀ i, i + 1 < rel.length → ¬(rel[i]? = some 47 ∧ rel[i + 1]? = some 46)) ∧
  (∀ b ∈ rel, ¬unsafeByteProp b)

private theorem checkAllSegmentsSafe_splitSlashAux (rel acc : List UInt8) :
    checkAllSegmentsSafe (splitSlashAux acc rel) = true ↔ validRemainingAfterAcc acc rel := by
  induction rel generalizing acc with
  | nil =>
    simp only [splitSlashAux, checkAllSegmentsSafe, Bool.ite_eq_true_distrib]
    have hseg_iff : checkIfSegmentIsSafeToServe acc.reverse = true ↔
        acc ≠ [] ∧ acc.reverse.head? ≠ some 46 ∧ ∀ b ∈ acc, ¬unsafeByteProp b := by
      rw [checkSegment_iff_specSafeSegment]
      simp only [specSafeSegment, ne_eq, List.reverse_eq_nil_iff, List.mem_reverse]
    cases hseg : checkIfSegmentIsSafeToServe acc.reverse
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hv
      rcases hv with ⟨hacc, hnil, hhead, _, _, _, _⟩
      have haccNe : acc ≠ [] := by
        intro hnilEq
        exact (hnil hnilEq).1 rfl
      have hok : checkIfSegmentIsSafeToServe acc.reverse = true :=
        hseg_iff.mpr ⟨haccNe, hhead haccNe, hacc⟩
      rw [hseg] at hok
      contradiction
    · simp only [↓reduceIte, true_iff]
      obtain ⟨haccNe, hhead, hacc⟩ := hseg_iff.mp hseg
      refine ⟨hacc, fun h => absurd h haccNe, fun _ => hhead, fun h => absurd rfl h,
        fun i hi => by simp at hi, fun i hi => by simp at hi, fun b hb => by simp at hb⟩
  | cons b rest ih =>
    by_cases hslash : b = 47
    · subst hslash
      simp only [splitSlashAux, beq_self_eq_true, ↓reduceIte, checkAllSegmentsSafe]
      have hseg_iff : checkIfSegmentIsSafeToServe acc.reverse = true ↔
          acc ≠ [] ∧ acc.reverse.head? ≠ some 46 ∧ ∀ x ∈ acc, ¬unsafeByteProp x := by
        rw [checkSegment_iff_specSafeSegment]
        simp only [specSafeSegment, ne_eq, List.reverse_eq_nil_iff, List.mem_reverse]
      have hboth :
          (if checkIfSegmentIsSafeToServe acc.reverse = true then checkAllSegmentsSafe (splitSlashAux [] rest) else false) = true ↔
          (checkIfSegmentIsSafeToServe acc.reverse = true ∧ checkAllSegmentsSafe (splitSlashAux [] rest) = true) := by
        cases checkIfSegmentIsSafeToServe acc.reverse <;> simp
      rw [hboth, hseg_iff, ih []]
      unfold validRemainingAfterAcc
      constructor
      · rintro ⟨⟨haccNe, hhead, hacc⟩, ⟨_, hnilRest, _, hlastRest, hadj47, hadj46, hbytes⟩⟩
        have hrest := hnilRest rfl
        refine ⟨hacc, fun h => absurd h haccNe, fun _ => hhead, fun _ => ?_, ?_, ?_, ?_⟩
        · rw [getLast?_cons]
          simp [hrest.1, hlastRest hrest.1]
        · rw [adj_cons]
          exact ⟨fun ⟨_, h47⟩ => hrest.2.1 h47, hadj47⟩
        · rw [adj_cons]
          exact ⟨fun ⟨_, h46⟩ => hrest.2.2 h46, hadj46⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact not_unsafeByte_slash
          · exact hbytes x hx
      · rintro ⟨hacc, hnil, hhead, hlast, hadj47, hadj46, hbytes⟩
        have haccNe : acc ≠ [] := by
          intro haccNil
          have hbad := (hnil haccNil).2.1
          simp at hbad
        have hrestNe : rest ≠ [] := by
          intro hrestNil
          subst hrestNil
          have hl := hlast (List.cons_ne_nil 47 [])
          simp at hl
        have hadj47' := (adj_cons 47 47 47 rest).mp hadj47
        have hadj46' := (adj_cons 47 47 46 rest).mp hadj46
        have hbytes' : ∀ x ∈ rest, ¬unsafeByteProp x :=
          fun x hx => hbytes x (List.mem_cons_of_mem 47 hx)
        refine ⟨⟨haccNe, hhead haccNe, hacc⟩, ⟨fun _ h => by simp at h, ?_, fun h => absurd rfl h, fun _ => ?_,
          hadj47'.2, hadj46'.2, hbytes'⟩⟩
        · intro _
          exact ⟨hrestNe, fun h47 => hadj47'.1 ⟨rfl, h47⟩, fun h46 => hadj46'.1 ⟨rfl, h46⟩⟩
        · have hl := hlast (List.cons_ne_nil 47 rest)
          rw [getLast?_cons] at hl
          simpa [hrestNe] using hl
    · have hbne : (b == 47) = false := beq_false_of_ne hslash
      simp only [splitSlashAux, hbne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (b :: acc)]
      unfold validRemainingAfterAcc
      constructor
      · rintro ⟨hbAcc, _, hrevHead, hlast, hadj47, hadj46, hbytes⟩
        have hb : ¬unsafeByteProp b := hbAcc b (List.mem_cons_self)
        have hacc : ∀ x ∈ acc, ¬unsafeByteProp x :=
          fun x hx => hbAcc x (List.mem_cons_of_mem b hx)
        have hrevHead' := hrevHead (List.cons_ne_nil b acc)
        rw [List.reverse_cons, head?_reverse_append_singleton] at hrevHead'
        refine ⟨hacc, ?_, ?_, fun _ => ?_, ?_, ?_, ?_⟩
        · intro haccNil
          subst haccNil
          simp only [↓reduceIte] at hrevHead'
          exact ⟨List.cons_ne_nil b rest, fun h => by simp at h; exact hslash h, hrevHead'⟩
        · intro haccNe
          simpa [haccNe] using hrevHead'
        · rw [getLast?_cons]
          by_cases hr : rest = []
          · simp [hr, hslash]
          · simp [hr, hlast hr]
        · rw [adj_cons]
          exact ⟨fun ⟨h, _⟩ => hslash h, hadj47⟩
        · rw [adj_cons]
          exact ⟨fun ⟨h, _⟩ => hslash h, hadj46⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hb
          · exact hbytes x hx
      · rintro ⟨hacc, hnil, hhead, hlast, hadj47, hadj46, hbytes⟩
        have hb : ¬unsafeByteProp b := hbytes b (List.mem_cons_self)
        have hbytes' : ∀ x ∈ rest, ¬unsafeByteProp x :=
          fun x hx => hbytes x (List.mem_cons_of_mem b hx)
        have hadj47' := (adj_cons b 47 47 rest).mp hadj47
        have hadj46' := (adj_cons b 47 46 rest).mp hadj46
        refine ⟨?_, fun h => absurd h (List.cons_ne_nil b acc), fun _ => ?_, fun hr => ?_,
          hadj47'.2, hadj46'.2, hbytes'⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hb
          · exact hacc x hx
        · rw [List.reverse_cons, head?_reverse_append_singleton]
          by_cases haccNil : acc = []
          · subst haccNil
            simpa using (hnil rfl).2.2
          · simpa [haccNil] using hhead haccNil
        · have hl := hlast (List.cons_ne_nil b rest)
          rw [getLast?_cons] at hl
          simpa [hr] using hl

private theorem checkAllSegmentsSafe_splitSlash_iff (rel : List UInt8) :
    checkAllSegmentsSafe (splitSlash rel) = true ↔ specValidRelativePath rel := by
  unfold splitSlash
  rw [checkAllSegmentsSafe_splitSlashAux]
  unfold validRemainingAfterAcc specValidRelativePath
  constructor
  · rintro ⟨_, hnil, _, hlast, hadj47, hadj46, hbytes⟩
    have h0 := hnil rfl
    exact ⟨h0.1, h0.2.1, hlast h0.1, h0.2.2, hadj47, hadj46, hbytes⟩
  · rintro ⟨hne, h47, hlast, h46, hadj47, hadj46, hbytes⟩
    exact ⟨fun _ hx => by simp at hx, fun _ => ⟨hne, h47, h46⟩, fun h => absurd rfl h,
      fun _ => hlast, hadj47, hadj46, hbytes⟩

private theorem trimRightSlash_nonempty_imp_nonempty (xs : List UInt8)
    (h : trimRightSlash xs ≠ []) : xs ≠ [] := by
  intro hnil
  subst hnil
  exact h rfl

theorem buildPath_iff_spec (urlPrefix root targetPath built : List UInt8) :
    buildTheStaticFilePath urlPrefix root targetPath = some built ↔
    specBuiltStaticPath urlPrefix root targetPath built := by
  unfold buildTheStaticFilePath specBuiltStaticPath
  dsimp only
  by_cases hvalid : validUrlPrefix urlPrefix = true
  · rw [and_iff_right ((validUrlPrefix_iff_spec urlPrefix).mp hvalid)]
    simp only [hvalid, Bool.not_true, Bool.false_or]
    by_cases hroot : (trimRightSlash root).isEmpty = true
    · simp only [hroot, Bool.true_or, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, _, _, _, _, hne⟩
      exact hne (List.isEmpty_iff.mp hroot)
    · have hrootF : (trimRightSlash root).isEmpty = false := Bool.eq_false_iff.mpr hroot
      have hrootNe : trimRightSlash root ≠ [] := by
        intro hnil; simp [hnil] at hrootF
      by_cases hpfx : startsWithBytes targetPath urlPrefix = true
      · have hnp : (!startsWithBytes targetPath urlPrefix) = false := by simp [hpfx]
        simp only [hrootF, hnp, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rel0, hrel0⟩ := (startsWithBytes_iff_exists targetPath urlPrefix).mp hpfx
        have hdrop : targetPath.drop urlPrefix.length = rel0 := by
          rw [hrel0, List.drop_left]
        rw [hdrop]
        by_cases hlen : ((rel0.length : Int) == 0 ||
            (root.length : Int) + 1 + (rel0.length : Int) + 4 > staticMaximumPathByteCount) = true
        · simp only [hlen, ↓reduceIte]
          constructor
          · intro h; contradiction
          · rintro ⟨rel, hEq, hspec, hbound, _⟩
            have hsame : rel = rel0 := List.append_cancel_left (hEq.symm.trans hrel0)
            subst hsame
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen
            exfalso
            rcases hlen with h0 | hgt
            · have hne := hspec.1
              have hzero : rel.length = 0 := by omega
              exact hne (List.eq_nil_of_length_eq_zero hzero)
            · omega
        · have hlenF : ((rel0.length : Int) == 0 ||
              (root.length : Int) + 1 + (rel0.length : Int) + 4 > staticMaximumPathByteCount) = false := by
            cases h : ((rel0.length : Int) == 0 ||
                (root.length : Int) + 1 + (rel0.length : Int) + 4 > staticMaximumPathByteCount)
            · rfl
            · exact absurd h hlen
          simp only [hlenF, Bool.false_eq_true, ↓reduceIte]
          have hbound0 : (root.length : Int) + 1 + (rel0.length : Int) + 4 ≤ staticMaximumPathByteCount := by
            unfold staticMaximumPathByteCount at hlenF ⊢
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hlenF
            omega
          by_cases hsegs : checkAllSegmentsSafe (splitSlash rel0) = true
          · have hnsegs : (!checkAllSegmentsSafe (splitSlash rel0)) = false := by simp [hsegs]
            simp only [hnsegs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
            have hspec0 : specValidRelativePath rel0 := (checkAllSegmentsSafe_splitSlash_iff rel0).mp hsegs
            constructor
            · intro heq
              refine ⟨rel0, hrel0, hspec0, hbound0, heq.symm, hrootNe⟩
            · rintro ⟨rel, hEq, _, _, hbuilt, _⟩
              have hsame : rel = rel0 := List.append_cancel_left (hEq.symm.trans hrel0)
              subst hsame
              exact hbuilt.symm
          · have hsegsF : checkAllSegmentsSafe (splitSlash rel0) = false := by
              cases h : checkAllSegmentsSafe (splitSlash rel0)
              · rfl
              · exact absurd h hsegs
            simp only [hsegsF, Bool.not_false, ↓reduceIte]
            constructor
            · intro h; cases h
            · rintro ⟨rel, hEq, hspec, _, _, _⟩
              have hsame : rel = rel0 := List.append_cancel_left (hEq.symm.trans hrel0)
              subst hsame
              have hok := (checkAllSegmentsSafe_splitSlash_iff rel).mpr hspec
              rw [hsegsF] at hok
              cases hok
      · have hpf : startsWithBytes targetPath urlPrefix = false := by
          cases h : startsWithBytes targetPath urlPrefix
          · rfl
          · exact absurd h hpfx
        simp only [hrootF, hpf, Bool.false_or, Bool.not_false, ↓reduceIte]
        constructor
        · intro h; contradiction
        · rintro ⟨rel, hEq, _⟩
          have htrue := (startsWithBytes_iff_exists targetPath urlPrefix).mpr ⟨rel, hEq⟩
          rw [hpf] at htrue
          contradiction
  · have hnv : validUrlPrefix urlPrefix = false := Bool.eq_false_iff.mpr hvalid
    simp only [hnv, Bool.not_false, Bool.true_or, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hspec, _⟩
    exact hvalid ((validUrlPrefix_iff_spec urlPrefix).mpr hspec)

theorem createTheStaticFilesAccepts_iff (urlPrefix root : List UInt8) :
    createTheStaticFilesAccepts urlPrefix root = true ↔
    specValidUrlPrefix urlPrefix ∧ trimRightSlash root ≠ [] := by
  unfold createTheStaticFilesAccepts
  rw [Bool.and_eq_true, validUrlPrefix_iff_spec]
  constructor
  · rintro ⟨hp, hr⟩
    refine ⟨hp, ?_⟩
    cases h : trimRightSlash root with
    | nil => simp [h] at hr
    | cons _ _ => simp
  · rintro ⟨hp, hr⟩
    refine ⟨hp, ?_⟩
    cases h : trimRightSlash root with
    | nil => exact absurd h hr
    | cons _ _ => rfl

theorem buildPath_rejects_invalid_url_prefix (urlPrefix root targetPath : List UInt8)
    (hbad : ¬specValidUrlPrefix urlPrefix) :
    buildTheStaticFilePath urlPrefix root targetPath = none := by
  cases h : buildTheStaticFilePath urlPrefix root targetPath with
  | none => rfl
  | some built =>
    exfalso
    exact hbad ((buildPath_iff_spec urlPrefix root targetPath built).mp h).1

theorem staticFilesServeThePath_iff (urlPrefix targetPath : List UInt8) :
    staticFilesServeThePath urlPrefix targetPath = true ↔
    ∃ rest, targetPath = urlPrefix ++ rest :=
  startsWithBytes_iff_exists targetPath urlPrefix

theorem buildPath_root_prefix_and_bounds (urlPrefix root targetPath built : List UInt8)
    (hok : buildTheStaticFilePath urlPrefix root targetPath = some built) :
    specValidUrlPrefix urlPrefix ∧
    root ≠ [] ∧
    trimRightSlash root ≠ [] ∧
    (∃ rel, rel ≠ [] ∧
      built = trimRightSlash root ++ [47] ++ rel ∧
      (root.length : Int) + 1 + (rel.length : Int) + 4 ≤ staticMaximumPathByteCount) ∧
    (built.length : Int) ≤ staticMaximumPathByteCount - 4 ∧
    (∀ ext : List UInt8, ext.length ≤ 3 →
      ((built ++ ext).length : Int) < staticMaximumPathByteCount) ∧
    fitsInt64 ((root.length : Int) + 1 + ((targetPath.drop urlPrefix.length).length : Int) + 4) := by
  obtain ⟨hvalidPfx, rel, htarget, hspec, hbound, hbuilt, hrootNe⟩ :=
    (buildPath_iff_spec urlPrefix root targetPath built).mp hok
  have htrim : (trimRightSlash root).length ≤ root.length := trimRightSlash_length_le root
  have hdrop : targetPath.drop urlPrefix.length = rel := by
    rw [htarget, List.drop_left]
  have hlen : built.length = (trimRightSlash root).length + 1 + rel.length := by
    rw [hbuilt]
    simp only [List.length_append, List.length_singleton]
  have hbuiltMax : (built.length : Int) ≤ staticMaximumPathByteCount - 4 := by
    unfold staticMaximumPathByteCount at hbound ⊢
    omega
  refine ⟨hvalidPfx, trimRightSlash_nonempty_imp_nonempty root hrootNe, hrootNe,
    ⟨rel, hspec.1, hbuilt, hbound⟩, hbuiltMax, ?_, ?_⟩
  · intro ext hext
    simp only [List.length_append]
    unfold staticMaximumPathByteCount at hbuiltMax ⊢
    omega
  · rw [hdrop]
    unfold fitsInt64 int64Min int64Max staticMaximumPathByteCount at *
    omega

private theorem splitSlashAux_mem_props (rel acc seg : List UInt8)
    (hacc47 : ∀ b ∈ acc, b ≠ 47)
    (hmem : seg ∈ splitSlashAux acc rel) :
    (∀ b ∈ seg, b ≠ 47) ∧
    (checkAllSegmentsSafe (splitSlashAux acc rel) = true → checkIfSegmentIsSafeToServe seg = true) := by
  induction rel generalizing acc with
  | nil =>
    simp only [splitSlashAux, List.mem_singleton] at hmem
    subst hmem
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [List.mem_reverse] at hb
      exact hacc47 b hb
    · intro hsafe
      simp only [splitSlashAux, checkAllSegmentsSafe] at hsafe
      cases h : checkIfSegmentIsSafeToServe acc.reverse
      · rw [h] at hsafe; simp at hsafe
      · rfl
  | cons b rest ih =>
    by_cases hslash : b = 47
    · subst hslash
      simp only [splitSlashAux, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hmem
      simp only [splitSlashAux, beq_self_eq_true, ↓reduceIte, checkAllSegmentsSafe]
      rcases hmem with rfl | hrest
      · refine ⟨fun x hx => hacc47 x (List.mem_reverse.mp hx), ?_⟩
        intro hsafe
        cases h : checkIfSegmentIsSafeToServe acc.reverse
        · rw [h] at hsafe; simp at hsafe
        · rfl
      · have ih' := ih [] (fun _ hx => by simp at hx) hrest
        refine ⟨ih'.1, ?_⟩
        intro hsafe
        cases h : checkIfSegmentIsSafeToServe acc.reverse
        · rw [h] at hsafe; simp at hsafe
        · simp only [h, ↓reduceIte] at hsafe
          exact ih'.2 hsafe
    · have hbne : (b == 47) = false := beq_false_of_ne hslash
      simp only [splitSlashAux, hbne, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
      have hacc' : ∀ x ∈ b :: acc, x ≠ 47 := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hslash
        · exact hacc47 x hx
      exact ih (b :: acc) hacc' hmem

theorem buildPath_no_escape_segments (urlPrefix root targetPath built : List UInt8)
    (hok : buildTheStaticFilePath urlPrefix root targetPath = some built) :
    let rel := targetPath.drop urlPrefix.length
    specValidRelativePath rel ∧
    (∀ seg ∈ splitSlash rel,
      seg ≠ [] ∧
      seg ≠ [46] ∧
      seg ≠ [46, 46] ∧
      seg.head? ≠ some 46 ∧
      (∀ b ∈ seg, b ≠ 47 ∧ ¬unsafeByteProp b)) := by
  obtain ⟨_, rel0, htarget, hspec, _, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp hok
  have hdrop : targetPath.drop urlPrefix.length = rel0 := by
    rw [htarget, List.drop_left]
  simp only
  rw [hdrop]
  refine ⟨hspec, ?_⟩
  have hsafeAll : checkAllSegmentsSafe (splitSlash rel0) = true :=
    (checkAllSegmentsSafe_splitSlash_iff rel0).mpr hspec
  intro seg hmem
  have hprops := splitSlashAux_mem_props rel0 [] seg (fun _ hx => by simp at hx) hmem
  have hsegSafe : specSafeSegment seg := (checkSegment_iff_specSafeSegment seg).mp (hprops.2 hsafeAll)
  refine ⟨hsegSafe.1, ?_, ?_, hsegSafe.2.1, fun b hb => ⟨hprops.1 b hb, hsegSafe.2.2 b hb⟩⟩
  · intro heq
    rw [heq] at hsegSafe
    exact hsegSafe.2.1 rfl
  · intro heq
    rw [heq] at hsegSafe
    exact hsegSafe.2.1 rfl

theorem buildPath_rejects_attack_classes (urlPrefix root targetPath : List UInt8) :
    (¬startsWithBytes targetPath urlPrefix = true →
      buildTheStaticFilePath urlPrefix root targetPath = none) ∧
    (buildTheStaticFilePath urlPrefix root urlPrefix = none) ∧
    ((∃ b ∈ targetPath.drop urlPrefix.length, unsafeByteProp b) →
      buildTheStaticFilePath urlPrefix root targetPath = none) ∧
    ((∃ i, i + 1 < (targetPath.drop urlPrefix.length).length ∧
        (targetPath.drop urlPrefix.length)[i]? = some 47 ∧
        (targetPath.drop urlPrefix.length)[i + 1]? = some 47) →
      buildTheStaticFilePath urlPrefix root targetPath = none) ∧
    ((∃ i, i + 1 < (targetPath.drop urlPrefix.length).length ∧
        (targetPath.drop urlPrefix.length)[i]? = some 47 ∧
        (targetPath.drop urlPrefix.length)[i + 1]? = some 46) →
      buildTheStaticFilePath urlPrefix root targetPath = none) ∧
    (((root.length : Int) + 1 + ((targetPath.drop urlPrefix.length).length : Int) + 4 >
        staticMaximumPathByteCount) →
      buildTheStaticFilePath urlPrefix root targetPath = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hnp
    cases h : buildTheStaticFilePath urlPrefix root targetPath with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp h
      exact hnp ((startsWithBytes_iff_exists targetPath urlPrefix).mpr ⟨rel, hEq⟩)
  · cases h : buildTheStaticFilePath urlPrefix root urlPrefix with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, hspec, _⟩ := (buildPath_iff_spec urlPrefix root urlPrefix built).mp h
      have hnil : rel = [] := by
        have := congrArg List.length hEq
        simp at this
        exact this
      exact hspec.1 hnil
  · rintro ⟨b, hb, hbad⟩
    cases h : buildTheStaticFilePath urlPrefix root targetPath with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, hspec, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp h
      have hdrop : targetPath.drop urlPrefix.length = rel := by
        rw [hEq, List.drop_left]
      rw [hdrop] at hb
      exact (hspec.2.2.2.2.2.2 b hb) hbad
  · rintro ⟨i, hi, h1, h2⟩
    cases h : buildTheStaticFilePath urlPrefix root targetPath with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, hspec, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp h
      have hdrop : targetPath.drop urlPrefix.length = rel := by
        rw [hEq, List.drop_left]
      rw [hdrop] at hi h1 h2
      exact hspec.2.2.2.2.1 i hi ⟨h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    cases h : buildTheStaticFilePath urlPrefix root targetPath with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, hspec, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp h
      have hdrop : targetPath.drop urlPrefix.length = rel := by
        rw [hEq, List.drop_left]
      rw [hdrop] at hi h1 h2
      exact hspec.2.2.2.2.2.1 i hi ⟨h1, h2⟩
  · intro hgt
    cases h : buildTheStaticFilePath urlPrefix root targetPath with
    | none => rfl
    | some built =>
      exfalso
      obtain ⟨_, rel, hEq, _, hbound, _⟩ := (buildPath_iff_spec urlPrefix root targetPath built).mp h
      have hdrop : targetPath.drop urlPrefix.length = rel := by
        rw [hEq, List.drop_left]
      rw [hdrop] at hgt
      omega

theorem buildPath_injective (urlPrefix root t1 t2 built : List UInt8)
    (h1 : buildTheStaticFilePath urlPrefix root t1 = some built)
    (h2 : buildTheStaticFilePath urlPrefix root t2 = some built) :
    t1 = t2 := by
  obtain ⟨_, rel1, ht1, _, _, hb1, _⟩ := (buildPath_iff_spec urlPrefix root t1 built).mp h1
  obtain ⟨_, rel2, ht2, _, _, hb2, _⟩ := (buildPath_iff_spec urlPrefix root t2 built).mp h2
  have heq : trimRightSlash root ++ [47] ++ rel1 = trimRightSlash root ++ [47] ++ rel2 :=
    hb1.symm.trans hb2
  have hrel : rel1 = rel2 := List.append_cancel_left heq
  rw [ht1, ht2, hrel]

private theorem suffix_disjoint_of_not_endsWith (xs s1 s2 : List UInt8)
    (h12 : endsWithBytes s2 s1 = false)
    (h21 : endsWithBytes s1 s2 = false)
    (hs1 : hasSuffixProp xs s1)
    (hs2 : hasSuffixProp xs s2) : False := by
  rcases hs1 with ⟨p1, hp1⟩
  rcases hs2 with ⟨p2, hp2⟩
  have heq : p1 ++ s1 = p2 ++ s2 := hp1.symm.trans hp2
  by_cases hle : s1.length ≤ s2.length
  · have hlen : p1.length = p2.length + (s2.length - s1.length) := by
      have := congrArg List.length heq
      simp only [List.length_append] at this
      omega
    have hdrop := congrArg (List.drop p1.length) heq
    rw [List.drop_left, hlen, List.drop_append] at hdrop
    have hdrop2 : p2.length + (s2.length - s1.length) - p2.length = s2.length - s1.length := by omega
    have hdrop1 : List.drop (p2.length + (s2.length - s1.length)) p2 = [] := by
      apply List.drop_eq_nil_of_le
      omega
    rw [hdrop1, List.nil_append, hdrop2] at hdrop
    have htrue : endsWithBytes s2 s1 = true := by
      simp [endsWithBytes, hle, hdrop.symm]
    rw [h12] at htrue
    contradiction
  · have hle2 : s2.length ≤ s1.length := by omega
    have hlen : p2.length = p1.length + (s1.length - s2.length) := by
      have := congrArg List.length heq
      simp only [List.length_append] at this
      omega
    have hdrop := congrArg (List.drop p2.length) heq.symm
    rw [List.drop_left, hlen, List.drop_append] at hdrop
    have hdrop2 : p1.length + (s1.length - s2.length) - p1.length = s1.length - s2.length := by omega
    have hdrop1 : List.drop (p1.length + (s1.length - s2.length)) p1 = [] := by
      apply List.drop_eq_nil_of_le
      omega
    rw [hdrop1, List.nil_append, hdrop2] at hdrop
    have htrue : endsWithBytes s1 s2 = true := by
      simp [endsWithBytes, hle2, hdrop.symm]
    rw [h21] at htrue
    contradiction

private theorem knownSuffix_unique (xs s1 s2 : List UInt8)
    (hm1 : s1 ∈ knownStaticSuffixes) (hm2 : s2 ∈ knownStaticSuffixes)
    (hs1 : hasSuffixProp xs s1) (hs2 : hasSuffixProp xs s2) :
    s1 = s2 := by
  have hpair : ∀ a ∈ knownStaticSuffixes, ∀ b ∈ knownStaticSuffixes,
      a ≠ b → endsWithBytes b a = false := by
    decide
  by_cases hne : s1 = s2
  · exact hne
  · exfalso
    exact suffix_disjoint_of_not_endsWith xs s1 s2 (hpair s1 hm1 s2 hm2 hne) (hpair s2 hm2 s1 hm1 (Ne.symm hne)) hs1 hs2

theorem findContentType_sound (filePath : List UInt8) :
    specContentType filePath (findTheStaticContentType filePath) := by
  unfold findTheStaticContentType specContentType
  by_cases h1 : endsWithBytes filePath extJpg || endsWithBytes filePath extJpeg
  · simp only [h1, ↓reduceIte]
    left
    rw [Bool.or_eq_true, endsWithBytes_iff_hasSuffixProp, endsWithBytes_iff_hasSuffixProp] at h1
    exact ⟨h1, trivial⟩
  · have h1F : (endsWithBytes filePath extJpg || endsWithBytes filePath extJpeg) = false := by
      cases h : endsWithBytes filePath extJpg || endsWithBytes filePath extJpeg
      · rfl
      · exact absurd h h1
    simp only [h1F, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : endsWithBytes filePath extPng = true
    · simp only [h2, ↓reduceIte]
      right; left
      exact ⟨(endsWithBytes_iff_hasSuffixProp _ _).mp h2, trivial⟩
    · have h2F : endsWithBytes filePath extPng = false := by
        cases h : endsWithBytes filePath extPng <;> simp_all
      simp only [h2F, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : endsWithBytes filePath extWebp = true
      · simp only [h3, ↓reduceIte]
        right; right; left
        exact ⟨(endsWithBytes_iff_hasSuffixProp _ _).mp h3, trivial⟩
      · have h3F : endsWithBytes filePath extWebp = false := by
          cases h : endsWithBytes filePath extWebp <;> simp_all
        simp only [h3F, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : endsWithBytes filePath extGif = true
        · simp only [h4, ↓reduceIte]
          right; right; right; left
          exact ⟨(endsWithBytes_iff_hasSuffixProp _ _).mp h4, trivial⟩
        · have h4F : endsWithBytes filePath extGif = false := by
            cases h : endsWithBytes filePath extGif <;> simp_all
          simp only [h4F, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : endsWithBytes filePath extAvif = true
          · simp only [h5, ↓reduceIte]
            right; right; right; right; left
            exact ⟨(endsWithBytes_iff_hasSuffixProp _ _).mp h5, trivial⟩
          · have h5F : endsWithBytes filePath extAvif = false := by
              cases h : endsWithBytes filePath extAvif <;> simp_all
            simp only [h5F, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : endsWithBytes filePath extSvg = true
            · simp only [h6, ↓reduceIte]
              right; right; right; right; right; left
              exact ⟨(endsWithBytes_iff_hasSuffixProp _ _).mp h6, trivial⟩
            · have h6F : endsWithBytes filePath extSvg = false := by
                cases h : endsWithBytes filePath extSvg <;> simp_all
              simp only [h6F, Bool.false_eq_true, ↓reduceIte]
              right; right; right; right; right; right
              refine ⟨?_, trivial⟩
              simp only [Bool.or_eq_false_iff] at h1F
              intro sfx hsfx hsuf
              simp only [knownStaticSuffixes, List.mem_cons, List.mem_nil_iff, or_false] at hsfx
              rcases hsfx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · have := (endsWithBytes_iff_hasSuffixProp filePath extJpg).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extJpeg).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extPng).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extWebp).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extGif).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extAvif).mpr hsuf; simp_all
              · have := (endsWithBytes_iff_hasSuffixProp filePath extSvg).mpr hsuf; simp_all

theorem specContentType_unique (filePath m1 m2 : List UInt8)
    (h1 : specContentType filePath m1)
    (h2 : specContentType filePath m2) :
    m1 = m2 := by
  rcases h1 with ⟨hj1, rfl⟩ | ⟨hp1, rfl⟩ | ⟨hw1, rfl⟩ | ⟨hg1, rfl⟩ | ⟨ha1, rfl⟩ | ⟨hs1, rfl⟩ | ⟨hn1, rfl⟩ <;>
  rcases h2 with ⟨hj2, rfl⟩ | ⟨hp2, rfl⟩ | ⟨hw2, rfl⟩ | ⟨hg2, rfl⟩ | ⟨ha2, rfl⟩ | ⟨hs2, rfl⟩ | ⟨hn2, rfl⟩
  all_goals
    try rfl
  · rcases hj1 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hp2) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hp2) (by decide)
  · rcases hj1 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hw2) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hw2) (by decide)
  · rcases hj1 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hg2) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hg2) (by decide)
  · rcases hj1 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj ha2) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj ha2) (by decide)
  · rcases hj1 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hs2) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hj hs2) (by decide)
  · rcases hj1 with hj | hj
    · exact absurd hj (hn2 _ (by decide))
    · exact absurd hj (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 hj) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 hj) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 hw2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 hg2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 ha2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hp1 hs2) (by decide)
  · exact absurd hp1 (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 hj) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 hj) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 hp2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 hg2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 ha2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hw1 hs2) (by decide)
  · exact absurd hw1 (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 hj) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 hj) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 hp2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 hw2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 ha2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hg1 hs2) (by decide)
  · exact absurd hg1 (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hj) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hj) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hp2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hw2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hg2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) ha1 hs2) (by decide)
  · exact absurd ha1 (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 hj) (by decide)
    · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 hj) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 hp2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 hw2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 hg2) (by decide)
  · exact absurd (knownSuffix_unique filePath _ _ (by decide) (by decide) hs1 ha2) (by decide)
  · exact absurd hs1 (hn2 _ (by decide))
  · rcases hj2 with hj | hj
    · exact absurd hj (hn1 _ (by decide))
    · exact absurd hj (hn1 _ (by decide))
  · exact absurd hp2 (hn1 _ (by decide))
  · exact absurd hw2 (hn1 _ (by decide))
  · exact absurd hg2 (hn1 _ (by decide))
  · exact absurd ha2 (hn1 _ (by decide))
  · exact absurd hs2 (hn1 _ (by decide))

theorem findContentType_iff_spec (filePath mime : List UInt8) :
    findTheStaticContentType filePath = mime ↔ specContentType filePath mime := by
  constructor
  · intro heq
    rw [← heq]
    exact findContentType_sound filePath
  · intro hspec
    exact specContentType_unique filePath _ _ (findContentType_sound filePath) hspec

theorem findContentType_in_allowed_mimes_and_header_safe (filePath : List UInt8) :
    findTheStaticContentType filePath ∈ allowedMimeTypes ∧
    ∀ b ∈ findTheStaticContentType filePath, 32 ≤ b.toNat ∧ b.toNat < 127 := by
  have hall : ∀ m ∈ allowedMimeTypes, ∀ b ∈ m, 32 ≤ b.toNat ∧ b.toNat < 127 := by
    decide
  have hmem : findTheStaticContentType filePath ∈ allowedMimeTypes := by
    unfold findTheStaticContentType allowedMimeTypes
    repeat (first | split | simp)
  exact ⟨hmem, hall _ hmem⟩

private theorem hasSuffix_slash_prepend_iff (a b sfx : List UInt8) (hno47 : 47 ∉ sfx) :
    hasSuffixProp (a ++ [47] ++ b) sfx ↔ hasSuffixProp b sfx := by
  constructor
  · rintro ⟨pfx, heq⟩
    have heq' : (a ++ [47]) ++ b = pfx ++ sfx := by
      simpa [List.append_assoc] using heq
    have hlenA : (a ++ [47]).length = a.length + 1 := by simp
    by_cases hle : sfx.length ≤ b.length
    · have hlen : pfx.length = (a ++ [47]).length + (b.length - sfx.length) := by
        have := congrArg List.length heq'
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hdrop := congrArg (List.drop pfx.length) heq'
      rw [List.drop_left, hlen, List.drop_append] at hdrop
      have h1 : List.drop ((a ++ [47]).length + (b.length - sfx.length)) (a ++ [47]) = [] := by
        apply List.drop_eq_nil_of_le
        omega
      have h2 : (a ++ [47]).length + (b.length - sfx.length) - (a ++ [47]).length = b.length - sfx.length := by
        omega
      rw [h1, List.nil_append, h2] at hdrop
      refine ⟨b.take (b.length - sfx.length), ?_⟩
      have hsplit := List.take_append_drop (b.length - sfx.length) b
      rw [hdrop] at hsplit
      exact hsplit.symm
    · have hgt : b.length < sfx.length := by omega
      have hlen : pfx.length + (sfx.length - b.length) = (a ++ [47]).length := by
        have := congrArg List.length heq'
        simp only [List.length_append, List.length_singleton] at this
        omega
      have hdrop := congrArg (List.drop pfx.length) heq'
      rw [List.drop_left] at hdrop
      have hpfx_le : pfx.length < (a ++ [47]).length := by omega
      have hidx : (a ++ [47]).length - 1 - pfx.length < sfx.length := by omega
      have hget := congrArg (fun l => l[(a ++ [47]).length - 1 - pfx.length]?) hdrop
      rw [List.getElem?_drop] at hget
      have hsum : pfx.length + ((a ++ [47]).length - 1 - pfx.length) = (a ++ [47]).length - 1 := by omega
      rw [hsum] at hget
      have hleft : ((a ++ [47]) ++ b)[(a ++ [47]).length - 1]? = some 47 := by
        rw [List.getElem?_append_left (by simp)]
        simp
      rw [hleft] at hget
      have hmem : 47 ∈ sfx := by
        rw [List.getElem?_eq_getElem hidx] at hget
        have helem : sfx[(a ++ [47]).length - 1 - pfx.length] = 47 := Option.some.inj hget.symm
        rw [← helem]
        exact List.getElem_mem hidx
      exact absurd hmem hno47
  · rintro ⟨pfx, rfl⟩
    refine ⟨a ++ [47] ++ pfx, ?_⟩
    simp [List.append_assoc]

theorem findContentType_matches_target_for_built_path (urlPrefix root targetPath built : List UInt8)
    (hok : buildTheStaticFilePath urlPrefix root targetPath = some built) :
    findTheStaticContentType built = findTheStaticContentType targetPath := by
  obtain ⟨hvalidPfx, rel, htarget, _, _, hbuilt, _⟩ :=
    (buildPath_iff_spec urlPrefix root targetPath built).mp hok
  obtain ⟨pfx, hpfx⟩ := hvalidPfx.2.2
  have hno47 : ∀ sfx ∈ knownStaticSuffixes, 47 ∉ sfx := by decide
  have hspecTarget := findContentType_sound targetPath
  have hspecBuilt : specContentType built (findTheStaticContentType targetPath) := by
    rw [hbuilt]
    have hsfx : ∀ sfx ∈ knownStaticSuffixes,
        hasSuffixProp (trimRightSlash root ++ [47] ++ rel) sfx ↔
        hasSuffixProp targetPath sfx := by
      intro sfx hm
      rw [hasSuffix_slash_prepend_iff (trimRightSlash root) rel sfx (hno47 sfx hm)]
      rw [htarget, hpfx]
      rw [hasSuffix_slash_prepend_iff pfx rel sfx (hno47 sfx hm)]
    have hjpg := hsfx extJpg (by decide)
    have hjpeg := hsfx extJpeg (by decide)
    have hpng := hsfx extPng (by decide)
    have hwebp := hsfx extWebp (by decide)
    have hgif := hsfx extGif (by decide)
    have havif := hsfx extAvif (by decide)
    have hsvg := hsfx extSvg (by decide)
    rcases hspecTarget with ⟨hj, hm⟩ | ⟨hp, hm⟩ | ⟨hw, hm⟩ | ⟨hg, hm⟩ | ⟨ha, hm⟩ | ⟨hs, hm⟩ | ⟨hn, hm⟩
    · left; refine ⟨?_, hm⟩
      rcases hj with h | h
      · exact Or.inl (hjpg.mpr h)
      · exact Or.inr (hjpeg.mpr h)
    · right; left; exact ⟨hpng.mpr hp, hm⟩
    · right; right; left; exact ⟨hwebp.mpr hw, hm⟩
    · right; right; right; left; exact ⟨hgif.mpr hg, hm⟩
    · right; right; right; right; left; exact ⟨havif.mpr ha, hm⟩
    · right; right; right; right; right; left; exact ⟨hsvg.mpr hs, hm⟩
    · right; right; right; right; right; right
      refine ⟨fun sfx hmem hsuf => hn sfx hmem ((hsfx sfx hmem).mp hsuf), hm⟩
  exact (findContentType_iff_spec built _).mpr hspecBuilt

theorem findContentType_case_sensitive_fallback :
    findTheStaticContentType [97, 46, 74, 80, 71] = mimeOctet ∧
    findTheStaticContentType [97, 46, 80, 78, 71] = mimeOctet ∧
    findTheStaticContentType [97, 46, 83, 86, 71] = mimeOctet := by
  decide

/-! ## 4. Conformance Vectors -/

private def dedupByKey {α β : Type} [BEq β] (key : α → β) (xs : List α) : List α :=
  xs.foldl (fun acc item => if acc.any (fun y => key y == key item) then acc else acc ++ [item]) []

private def allWordsUpTo (alphabet : List UInt8) : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    let shorter := allWordsUpTo alphabet n
    let lenN := (allWordsUpTo alphabet n).filter (fun w => w.length == n)
    shorter ++ lenN.flatMap (fun w => alphabet.map (fun b => w ++ [b]))

private def curatedSegmentInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf "."
  , bytesOf ".."
  , bytesOf "..."
  , bytesOf ".hidden"
  , bytesOf ".htaccess"
  , bytesOf ".env"
  , bytesOf "..a"
  , bytesOf ".a"
  , bytesOf "a.jpg"
  , bytesOf "a..b.jpg"
  , bytesOf "asset_1-2.webp"
  , bytesOf "dir"
  , bytesOf "sub-dir_09"
  , bytesOf "%2e%2e"
  , bytesOf "a%20b"
  , bytesOf "%"
  , bytesOf "a%b"
  , bytesOf "\\"
  , bytesOf "a\\b"
  , bytesOf "..\\b"
  , [0]
  , [97, 0, 98]
  , [9]
  , [10]
  , [13]
  , [31]
  , [97, 31, 98]
  , [127]
  , [97, 127, 98]
  , bytesOf " "
  , bytesOf "!"
  , bytesOf "~"
  , bytesOf "a/b"
  , bytesOf "a/../b"
  , [128]
  , [195, 169]
  ]

private def segmentAlphabet : List UInt8 :=
  [46, 37, 92, 0, 127, 97]

def segmentVectors : List (List UInt8 × Bool) :=
  let inputs := dedupByKey id (curatedSegmentInputs ++ allWordsUpTo segmentAlphabet 3)
  inputs.map (fun seg => (seg, checkIfSegmentIsSafeToServe seg))

private def prefixInputs : List (List UInt8 × List UInt8) :=
  [ (bytesOf "/static/", bytesOf "/srv/static")
  , (bytesOf "/assets/v1/", bytesOf "/srv/static/")
  , (bytesOf "/", bytesOf "/srv/static")
  , (bytesOf "//", bytesOf "/srv/static")
  , (bytesOf "/a/", bytesOf "static")
  , (bytesOf "", bytesOf "/srv/static")
  , (bytesOf "static/", bytesOf "/srv/static")
  , (bytesOf "/static", bytesOf "/srv/static")
  , (bytesOf "static", bytesOf "/srv/static")
  , (bytesOf "/assets/v1", bytesOf "/srv/static")
  , (bytesOf "/static/", bytesOf "")
  , (bytesOf "/static/", bytesOf "/")
  , (bytesOf "/static/", bytesOf "///")
  ]

def prefixVectors : List (List UInt8 × List UInt8 × Bool × Bool) :=
  prefixInputs.map (fun (pfx, root) =>
    (pfx, root, validUrlPrefix pfx, createTheStaticFilesAccepts pfx root))

private def curatedPathInputs : List (List UInt8 × List UInt8 × List UInt8) :=
  let stdPrefix := bytesOf "/static/"
  let nestedPrefix := bytesOf "/assets/v1/"
  let rootPrefix := bytesOf "/"
  let stdRoot := bytesOf "/srv/static"
  let slashRoot := bytesOf "/srv/static/"
  let multiSlashRoot := bytesOf "/srv/static///"
  let rel1007 := List.replicate 1003 97 ++ bytesOf ".jpg"
  let rel1008 := List.replicate 1004 97 ++ bytesOf ".jpg"
  let rel1009 := List.replicate 1005 97 ++ bytesOf ".jpg"
  let rel1004 := List.replicate 1000 97 ++ bytesOf ".jpg"
  let rel1005 := List.replicate 1001 97 ++ bytesOf ".jpg"
  let rel1006 := List.replicate 1002 97 ++ bytesOf ".jpg"
  let root1018 := [47] ++ List.replicate 1017 97
  let root1019 := [47] ++ List.replicate 1018 97
  [ (stdPrefix, stdRoot, bytesOf "/static/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/dir/sub/img.png")
  , (stdPrefix, stdRoot, bytesOf "/static/a..b.webp")
  , (stdPrefix, stdRoot, bytesOf "/static/a.JPG")
  , (stdPrefix, stdRoot, bytesOf "/static/file name.svg")
  , (stdPrefix, slashRoot, bytesOf "/static/a.jpg")
  , (stdPrefix, multiSlashRoot, bytesOf "/static/dir/b.avif")
  , (nestedPrefix, stdRoot, bytesOf "/assets/v1/a.jpg")
  , (nestedPrefix, slashRoot, bytesOf "/assets/v1/dir/sub/app.js")
  , (rootPrefix, stdRoot, bytesOf "/a.jpg")
  , (rootPrefix, stdRoot, bytesOf "/dir/b.png")
  , (rootPrefix, stdRoot, bytesOf "/")
  , (rootPrefix, stdRoot, bytesOf "/../etc/passwd")
  , (bytesOf "", stdRoot, bytesOf "/static/a.jpg")
  , (bytesOf "/static", stdRoot, bytesOf "/static/a.jpg")
  , (bytesOf "static/", stdRoot, bytesOf "static/a.jpg")
  , (stdPrefix, bytesOf "/", bytesOf "/static/a.jpg")
  , (stdPrefix, bytesOf "///", bytesOf "/static/a.jpg")
  , (stdPrefix, bytesOf "", bytesOf "/static/a.jpg")
  , (stdPrefix, bytesOf "static", bytesOf "/static/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "")
  , (stdPrefix, stdRoot, bytesOf "/")
  , (stdPrefix, stdRoot, bytesOf "/static")
  , (stdPrefix, stdRoot, bytesOf "/static/")
  , (stdPrefix, stdRoot, bytesOf "/stati/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/STATIC/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/api/static/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static//a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a.jpg/")
  , (stdPrefix, stdRoot, bytesOf "/static/a//b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static///a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/.")
  , (stdPrefix, stdRoot, bytesOf "/static/..")
  , (stdPrefix, stdRoot, bytesOf "/static/./a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/../a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a/../b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a/./b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/dir/.")
  , (stdPrefix, stdRoot, bytesOf "/static/dir/..")
  , (stdPrefix, stdRoot, bytesOf "/static/.hidden.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/dir/.env")
  , (stdPrefix, stdRoot, bytesOf "/static/.../a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/%2e%2e/a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/%2Fetc%2Fpasswd")
  , (stdPrefix, stdRoot, bytesOf "/static/a%2Fb")
  , (stdPrefix, stdRoot, bytesOf "/static/a./b")
  , (stdPrefix, stdRoot, bytesOf "/static/a.")
  , (stdPrefix, stdRoot, bytesOf "/static/a%20b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a\\b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/..\\a.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [0] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [10] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [13] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [31] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [127] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, bytesOf "/static/a" ++ [128] ++ bytesOf "b.jpg")
  , (stdPrefix, stdRoot, stdPrefix ++ rel1007)
  , (stdPrefix, stdRoot, stdPrefix ++ rel1008)
  , (stdPrefix, stdRoot, stdPrefix ++ rel1009)
  , (stdPrefix, multiSlashRoot, stdPrefix ++ rel1004)
  , (stdPrefix, multiSlashRoot, stdPrefix ++ rel1005)
  , (stdPrefix, multiSlashRoot, stdPrefix ++ rel1006)
  , (stdPrefix, root1018, bytesOf "/static/a")
  , (stdPrefix, root1019, bytesOf "/static/a")
  ]

private def pathRelAlphabet : List UInt8 :=
  [47, 46, 37, 92, 0, 97]

def pathVectors : List (List UInt8 × List UInt8 × List UInt8 × Option (List UInt8)) :=
  let stdPrefix := bytesOf "/static/"
  let nestedPrefix := bytesOf "/assets/v1/"
  let rootPrefix := bytesOf "/"
  let stdExhaustive := (allWordsUpTo pathRelAlphabet 3).map (fun rel =>
    (stdPrefix, bytesOf "/srv/static", stdPrefix ++ rel))
  let slashExhaustive := (allWordsUpTo pathRelAlphabet 2).map (fun rel =>
    (stdPrefix, bytesOf "/srv/static/", stdPrefix ++ rel))
  let nestedExhaustive := (allWordsUpTo pathRelAlphabet 2).map (fun rel =>
    (nestedPrefix, bytesOf "/srv/static", nestedPrefix ++ rel))
  let rootExhaustive := (allWordsUpTo pathRelAlphabet 2).map (fun rel =>
    (rootPrefix, bytesOf "/srv/static", rootPrefix ++ rel))
  let inputs := dedupByKey id (curatedPathInputs ++ stdExhaustive ++ slashExhaustive ++ nestedExhaustive ++ rootExhaustive)
  inputs.map (fun (pfx, root, target) => (pfx, root, target, buildTheStaticFilePath pfx root target))

private def curatedContentTypeInputs : List (List UInt8) :=
  [ bytesOf ""
  , bytesOf ".jpg"
  , bytesOf ".jpeg"
  , bytesOf ".png"
  , bytesOf ".webp"
  , bytesOf ".gif"
  , bytesOf ".avif"
  , bytesOf ".svg"
  , bytesOf "a.jpg"
  , bytesOf "/srv/static/123.jpeg"
  , bytesOf "/srv/static/dir/pic.png"
  , bytesOf "/srv/static/a.webp"
  , bytesOf "/srv/static/anim.gif"
  , bytesOf "/srv/static/hero.avif"
  , bytesOf "/srv/static/icon.svg"
  , bytesOf "a.png.jpg"
  , bytesOf "a.jpg.png"
  , bytesOf "a.svg.gz"
  , bytesOf "a.jpg.br"
  , bytesOf "a.JPG"
  , bytesOf "a.Jpeg"
  , bytesOf "a.PNG"
  , bytesOf "a.WEBP"
  , bytesOf "a.GIF"
  , bytesOf "a.AVIF"
  , bytesOf "a.SVG"
  , bytesOf "jpg"
  , bytesOf "ajpg"
  , bytesOf ".jp"
  , bytesOf ".jpe"
  , bytesOf ".jpg1"
  , bytesOf ".jpg/"
  , bytesOf ".jpg" ++ [0]
  , bytesOf ".tiff"
  , bytesOf ".bmp"
  , bytesOf ".ico"
  , bytesOf ".html"
  , bytesOf ".js"
  ]

private def ctPrefixes : List (List UInt8) :=
  [bytesOf "", bytesOf "a", bytesOf "/static/", bytesOf ".png", bytesOf "x."]

private def ctSuffixes : List (List UInt8) :=
  [ bytesOf ".jpg", bytesOf ".jpeg", bytesOf ".png", bytesOf ".webp"
  , bytesOf ".gif", bytesOf ".avif", bytesOf ".svg", bytesOf ".JPG"
  , bytesOf ".png/", bytesOf ".jpgx", bytesOf ".txt", bytesOf ""
  ]

private def ctAlphabet : List UInt8 :=
  [46, 106, 112, 103, 47]

def contentTypeVectors : List (List UInt8 × List UInt8) :=
  let combo := ctPrefixes.flatMap (fun p => ctSuffixes.map (fun s => p ++ s))
  let shortWords := allWordsUpTo ctAlphabet 3
  let inputs := dedupByKey id (curatedContentTypeInputs ++ combo ++ shortWords)
  inputs.map (fun p => (p, findTheStaticContentType p))

/-! ## 5. Generated C3 Conformance Tests -/

private def emitPrefixEntry (v : List UInt8 × List UInt8 × Bool × Bool) : String :=
  "\t{ .url_prefix = " ++ c3Bytes v.1 ++
    ", .root = " ++ c3Bytes v.2.1 ++
    ", .expected_valid_prefix = " ++ c3Bool v.2.2.1 ++
    ", .expected_create_ok = " ++ c3Bool v.2.2.2 ++ " },"

private def emitSegmentEntry (v : List UInt8 × Bool) : String :=
  "\t{ .segment = " ++ c3Bytes v.1 ++ ", .expected_safe = " ++ c3Bool v.2 ++ " },"

private def emitPathEntry (v : List UInt8 × List UInt8 × List UInt8 × Option (List UInt8)) : String :=
  let (ok, out) := match v.2.2.2 with
    | some p => (true, p)
    | none => (false, [])
  "\t{ .url_prefix = " ++ c3Bytes v.1 ++
    ", .root = " ++ c3Bytes v.2.1 ++
    ", .target_path = " ++ c3Bytes v.2.2.1 ++
    ", .expected_ok = " ++ c3Bool ok ++
    ", .expected_path = " ++ c3Bytes out ++ " },"

private def emitContentTypeEntry (v : List UInt8 × List UInt8) : String :=
  "\t{ .file_path = " ++ c3Bytes v.1 ++ ", .expected_mime = " ++ c3Bytes v.2 ++ " },"

private def c3Source : String :=
  String.intercalate "\n"
    [ "module foundation::http;"
    , ""
    , "import std::core::string;"
    , "import std::io;"
    , ""
    , "struct LeanStaticPathsCreateVector"
    , "{"
    , "\tString url_prefix;"
    , "\tString root;"
    , "\tbool expected_valid_prefix;"
    , "\tbool expected_create_ok;"
    , "}"
    , ""
    , "struct LeanStaticPathsSegmentVector"
    , "{"
    , "\tString segment;"
    , "\tbool expected_safe;"
    , "}"
    , ""
    , "struct LeanStaticPathsPathVector"
    , "{"
    , "\tString url_prefix;"
    , "\tString root;"
    , "\tString target_path;"
    , "\tbool expected_ok;"
    , "\tString expected_path;"
    , "}"
    , ""
    , "struct LeanStaticPathsContentTypeVector"
    , "{"
    , "\tString file_path;"
    , "\tString expected_mime;"
    , "}"
    , ""
    , "LeanStaticPathsCreateVector[" ++ toString prefixVectors.length ++ "] lean_staticpaths_create_vectors = {"
    , String.intercalate "\n" (prefixVectors.map emitPrefixEntry)
    , "};"
    , ""
    , "LeanStaticPathsSegmentVector[" ++ toString segmentVectors.length ++ "] lean_staticpaths_segment_vectors = {"
    , String.intercalate "\n" (segmentVectors.map emitSegmentEntry)
    , "};"
    , ""
    , "LeanStaticPathsPathVector[" ++ toString pathVectors.length ++ "] lean_staticpaths_path_vectors = {"
    , String.intercalate "\n" (pathVectors.map emitPathEntry)
    , "};"
    , ""
    , "LeanStaticPathsContentTypeVector[" ++ toString contentTypeVectors.length ++ "] lean_staticpaths_content_type_vectors = {"
    , String.intercalate "\n" (contentTypeVectors.map emitContentTypeEntry)
    , "};"
    , ""
    , "fn void lean_staticpaths_create_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : lean_staticpaths_create_vectors)"
    , "\t{"
    , "\t\tassert(check_if_the_url_prefix_is_valid(vector.url_prefix) == vector.expected_valid_prefix, \"prefix vector %d\", vector_index);"
    , "\t\tStaticFiles*? created = create_the_static_files(vector.url_prefix, vector.root);"
    , "\t\tif (vector.expected_create_ok)"
    , "\t\t{"
    , "\t\t\tif (try sf = created)"
    , "\t\t\t{"
    , "\t\t\t\tdefer dispose_the_static_files(sf);"
    , "\t\t\t\tassert(sf.url_prefix == vector.url_prefix, \"create vector %d prefix\", vector_index);"
    , "\t\t\t\tassert(sf.root == vector.root, \"create vector %d root\", vector_index);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(false, \"create vector %d expected ok\", vector_index);"
    , "\t\t\t}"
    , "\t\t}"
    , "\t\telse"
    , "\t\t{"
    , "\t\t\tassert(@catch(created) == STATIC_FILES_REFUSED, \"create vector %d expected refusal\", vector_index);"
    , "\t\t}"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_staticpaths_segment_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : lean_staticpaths_segment_vectors)"
    , "\t{"
    , "\t\tbool actual_safe = check_if_the_segment_is_safe_to_serve(vector.segment);"
    , "\t\tassert(actual_safe == vector.expected_safe, \"segment vector %d\", vector_index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_staticpaths_path_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : lean_staticpaths_path_vectors)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tStaticFiles static_files = { .url_prefix = vector.url_prefix, .root = vector.root };"
    , "\t\t\tbool expected_serves = check_if_the_url_prefix_is_valid(vector.url_prefix) && vector.target_path.starts_with(vector.url_prefix);"
    , "\t\t\tassert(check_if_the_static_files_serve_the_path(&static_files, vector.target_path) == expected_serves, \"serve path vector %d\", vector_index);"
    , "\t\t\tString? actual_path = build_the_static_file_path(&static_files, vector.target_path);"
    , "\t\t\tif (vector.expected_ok)"
    , "\t\t\t{"
    , "\t\t\t\tif (try resolved = actual_path)"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(resolved == vector.expected_path, \"path vector %d mismatch\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t\telse"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(false, \"path vector %d expected ok\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tif (catch err = actual_path)"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(err == STATIC_FILE_PATH_REFUSED, \"path vector %d wrong fault\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t\telse"
    , "\t\t\t\t{"
    , "\t\t\t\t\tassert(false, \"path vector %d expected refusal\", vector_index);"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_staticpaths_content_type_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : lean_staticpaths_content_type_vectors)"
    , "\t{"
    , "\t\tString actual_mime = find_the_static_content_type(vector.file_path);"
    , "\t\tassert(actual_mime == vector.expected_mime, \"content type vector %d\", vector_index);"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_staticpaths_root_and_twin_integration_conformance() @test"
    , "{"
    , "\tassert(@catch(create_the_static_files(\"/static/\", \"\")) == STATIC_FILES_REFUSED, \"empty root refused\");"
    , "\tassert(@catch(create_the_static_files(\"/static/\", \"///\")) == STATIC_FILES_REFUSED, \"slash-only root refused\");"
    , "\tassert(@catch(create_the_static_files(\"\", \"/srv/static\")) == STATIC_FILES_REFUSED, \"empty prefix refused\");"
    , "\tassert(@catch(create_the_static_files(\"static/\", \"/srv/static\")) == STATIC_FILES_REFUSED, \"prefix missing leading slash refused\");"
    , "\tassert(@catch(create_the_static_files(\"/static\", \"/srv/static\")) == STATIC_FILES_REFUSED, \"prefix missing trailing slash refused\");"
    , "\tassert(!check_if_the_static_files_serve_the_path(null, \"/static/a.jpg\"), \"null struct never serves\");"
    , "\tassert(@catch(build_the_static_file_path(null, \"/static/a.jpg\")) == STATIC_FILE_PATH_REFUSED, \"null struct refused\");"
    , "\tStaticFiles empty_raw = { .url_prefix = \"/static/\", .root = \"\" };"
    , "\tassert(@catch(build_the_static_file_path(&empty_raw, \"/static/a.jpg\")) == STATIC_FILE_PATH_REFUSED, \"raw empty root refused\");"
    , "\t@pool()"
    , "\t{"
    , "\t\tStaticFiles*? created = create_the_static_files(\"/static/\", \"/srv/static\");"
    , "\t\tassert(@ok(created), \"valid static files created\");"
    , "\t\tif (try sf = created)"
    , "\t\t{"
    , "\t\t\tdefer dispose_the_static_files(sf);"
    , "\t\t\tchar[1008] rel_buf;"
    , "\t\t\tforeach (idx, &ch : rel_buf)"
    , "\t\t\t{"
    , "\t\t\t\t*ch = 'a';"
    , "\t\t\t}"
    , "\t\t\trel_buf[1004] = '.';"
    , "\t\t\trel_buf[1005] = 'j';"
    , "\t\t\trel_buf[1006] = 'p';"
    , "\t\t\trel_buf[1007] = 'g';"
    , "\t\t\tString max_target = string::tformat(\"/static/%s\", (String)rel_buf[..]);"
    , "\t\t\tString? built = build_the_static_file_path(sf, max_target);"
    , "\t\t\tif (try resolved = built)"
    , "\t\t\t{"
    , "\t\t\t\tassert(resolved.len == 1020, \"11 + 1 + 1008 = 1020\");"
    , "\t\t\t\tString out_enc = \"\";"
    , "\t\t\t\tassert(@catch(open_the_best_variant(resolved, \"br, gzip\", &out_enc)) == io::FILE_NOT_FOUND, \"twin probe stays under 1024\");"
    , "\t\t\t\tassert(string::tformat(\"%s.br\", resolved).len == 1023, \".br twin stays < 1024\");"
    , "\t\t\t\tassert(string::tformat(\"%s.gz\", resolved).len == 1023, \".gz twin stays < 1024\");"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tassert(false, \"max 1020 byte path should build\");"
    , "\t\t\t}"
    , "\t\t}"
    , "\t};"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_staticpaths_conformance_test.c3", c3Source)]

end HttpServerSpec.StaticPaths
