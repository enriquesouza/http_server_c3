import HttpServerSpec.Emit

namespace HttpServerSpec.RequestHead

open HttpServerSpec.Emit

-- ============================================================
-- 1. Constants (matching src/request.c3 and src/server.c3)
-- ============================================================

def requestMaximumHeaderSectionByteCount : Nat := 64 * 1024
def requestMaximumLineByteCount : Nat := 8 * 1024
def requestMaximumHeaderCount : Nat := 100
def requestMaximumPathPartCount : Nat := 12
def requestReadScratchByteCount : Nat := 8 * 1024
def requestMaximumTrailerCount : Nat := 100
def requestMaximumTrailerSectionByteCount : Nat := 64 * 1024
def theChunkSizeSanityBound : Int := (1 : Int) <<< 56
def int64Max : Int := 9223372036854775807
def requestHeadVectorBodyByteLimit : Nat := 2 * 1024 * 1024

def crByte : UInt8 := 13
def lfByte : UInt8 := 10
def tabByte : UInt8 := 9
def spaceByte : UInt8 := 32
def slashByte : UInt8 := 47
def colonByte : UInt8 := 58
def semiByte : UInt8 := 59
def qmarkByte : UInt8 := 63
def commaByte : UInt8 := 44

def clHeaderName : List UInt8 := [99, 111, 110, 116, 101, 110, 116, 45, 108, 101, 110, 103, 116, 104]
def teHeaderName : List UInt8 := [116, 114, 97, 110, 115, 102, 101, 114, 45, 101, 110, 99, 111, 100, 105, 110, 103]
def hostHeaderName : List UInt8 := [104, 111, 115, 116]
def connHeaderName : List UInt8 := [99, 111, 110, 110, 101, 99, 116, 105, 111, 110]
def chunkedBytes : List UInt8 := [99, 104, 117, 110, 107, 101, 100]
def closeBytes : List UInt8 := [99, 108, 111, 115, 101]
def keepAliveBytes : List UInt8 := [107, 101, 101, 112, 45, 97, 108, 105, 118, 101]
def http10Bytes : List UInt8 := [72, 84, 84, 80, 47, 49, 46, 48]
def http11Bytes : List UInt8 := [72, 84, 84, 80, 47, 49, 46, 49]

-- ============================================================
-- 2. Data Types
-- ============================================================

inductive HttpVersion where
  | http10
  | http11
  deriving DecidableEq, Repr, BEq

inductive RequestRefusalKind where
  | none
  | bodyTooLarge
  | requestLineTooLong
  | headerSectionTooLarge
  | headerPhaseTimedOut
  | bodyPhaseTimedOut
  | arenaExhausted
  deriving DecidableEq, Repr, BEq

inductive BodyReadOutcome where
  | ok (body : List UInt8) (remaining : List UInt8)
  | malformed
  | tooLarge
  deriving DecidableEq, Repr

structure HeaderPair where
  name : List UInt8
  value : List UInt8
  deriving DecidableEq, Repr

structure TargetParse where
  targetPath : List UInt8
  queryString : List UInt8
  hasQuery : Bool
  pathParts : List (List UInt8)
  pathPartCount : Nat
  deriving DecidableEq, Repr

structure ParsedRequestLine where
  method : List UInt8
  target : TargetParse
  version : HttpVersion
  deriving DecidableEq, Repr

structure ParsedHead where
  reqLine : ParsedRequestLine
  headers : List HeaderPair
  keepAlive : Bool
  deriving DecidableEq, Repr

structure ParsedRequest where
  method : List UInt8
  targetPath : List UInt8
  queryString : List UInt8
  hasQuery : Bool
  version : HttpVersion
  pathPartCount : Nat
  headers : List HeaderPair
  keepAlive : Bool
  body : List UInt8
  headEnd : Nat
  consumed : Nat
  deriving DecidableEq, Repr

inductive ParseResult where
  | ok (req : ParsedRequest)
  | error (refusal : RequestRefusalKind)
  deriving DecidableEq, Repr

-- ============================================================
-- 3. Executable Model (byte-for-byte mirror of src/request.c3)
-- ============================================================

def isOws (b : UInt8) : Bool :=
  b == 32 || b == 9

def isBlank (b : UInt8) : Bool :=
  b == 32 || b == 9

def isDigit (b : UInt8) : Bool :=
  48 ≤ b && b ≤ 57

def isXdigit (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 70) || (97 ≤ b && b ≤ 102)

def isGraph (b : UInt8) : Bool :=
  33 ≤ b && b ≤ 126

def isCntrl (b : UInt8) : Bool :=
  b ≤ 31 || b == 127

def isTokenByte (b : UInt8) : Bool :=
  b == 33 || b == 35 || b == 36 || b == 37 || b == 38 || b == 39 ||
  b == 42 || b == 43 || b == 45 || b == 46 ||
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) ||
  b == 94 || b == 95 || b == 96 ||
  (97 ≤ b && b ≤ 122) || b == 124 || b == 126

def toUpperByte (b : UInt8) : UInt8 :=
  if 97 ≤ b && b ≤ 122 then b - 32 else b

def eqIgnoreCase (a b : List UInt8) : Bool :=
  a.map toUpperByte == b.map toUpperByte

def isTextToken (bs : List UInt8) : Bool :=
  !bs.isEmpty && bs.all isTokenByte

def trimOws (bs : List UInt8) : List UInt8 :=
  ((bs.dropWhile isOws).reverse.dropWhile isOws).reverse

def noStrayControlByte : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    if b == 13 then
      match rest with
      | 10 :: tail => noStrayControlByte tail
      | _ => false
    else if b == 10 then false
    else if b == 9 then noStrayControlByte rest
    else if isCntrl b then false
    else noStrayControlByte rest

def findFirstByte (target : UInt8) : List UInt8 → Option Nat
  | [] => none
  | b :: bs => if b == target then some 0 else (findFirstByte target bs).map (· + 1)

def startsWithCRLFCRLF : List UInt8 → Bool
  | 13 :: 10 :: 13 :: 10 :: _ => true
  | _ => false

def findCRLFCRLF : List UInt8 → Option Nat
  | [] => none
  | bs@(_ :: rest) =>
    if startsWithCRLFCRLF bs then some 0 else (findCRLFCRLF rest).map (· + 1)

def readHeaderSectionLoop (bytes : List UInt8) (scanStart served : Nat) : Except RequestRefusalKind Nat :=
  let pending := bytes.take served
  match findCRLFCRLF (pending.drop scanStart) with
  | some foundOffset =>
    let sectionEnd := scanStart + foundOffset
    let reqLineEnd := (findFirstByte 13 pending).getD sectionEnd
    if reqLineEnd > requestMaximumLineByteCount then
      .error .requestLineTooLong
    else if sectionEnd > requestMaximumHeaderSectionByteCount then
      .error .headerSectionTooLarge
    else
      .ok sectionEnd
  | none =>
    if pending.length > requestMaximumHeaderSectionByteCount + 3 then
      .error .headerSectionTooLarge
    else if _h : served < bytes.length then
      let nextScan := if pending.length > scanStart + 3 then pending.length - 3 else scanStart
      let nextServed := min bytes.length (served + requestReadScratchByteCount)
      readHeaderSectionLoop bytes nextScan nextServed
    else
      .error .none
termination_by bytes.length - served
decreasing_by
  simp [requestReadScratchByteCount]
  omega

def readHeaderSectionChunkedLoop (bytes : List UInt8) (chunks : List Nat) (scanStart served : Nat) :
    Except RequestRefusalKind Nat :=
  let pending := bytes.take served
  match findCRLFCRLF (pending.drop scanStart) with
  | some foundOffset =>
    let sectionEnd := scanStart + foundOffset
    let reqLineEnd := (findFirstByte 13 pending).getD sectionEnd
    if reqLineEnd > requestMaximumLineByteCount then
      .error .requestLineTooLong
    else if sectionEnd > requestMaximumHeaderSectionByteCount then
      .error .headerSectionTooLarge
    else
      .ok sectionEnd
  | none =>
    if pending.length > requestMaximumHeaderSectionByteCount + 3 then
      .error .headerSectionTooLarge
    else
      match chunks with
      | [] => .error .none
      | c :: rest =>
        if served < bytes.length then
          let nextScan := if pending.length > scanStart + 3 then pending.length - 3 else scanStart
          let nextServed := min bytes.length (served + max c 1)
          readHeaderSectionChunkedLoop bytes rest nextScan nextServed
        else
          .error .none
termination_by chunks.length

def readHeaderSectionChunked (bytes : List UInt8) (chunks : List Nat) : Except RequestRefusalKind Nat :=
  match chunks with
  | [] => .error .none
  | c :: rest =>
    if bytes.isEmpty then .error .none
    else
      let initialServed := min bytes.length (max c 1)
      readHeaderSectionChunkedLoop bytes rest 0 initialServed

def readHeaderSection (bytes : List UInt8) : Except RequestRefusalKind Nat :=
  if bytes.isEmpty then .error .none
  else
    let initialServed := min bytes.length requestReadScratchByteCount
    readHeaderSectionLoop bytes 0 initialServed

def splitByByteAux (sep : UInt8) (acc : List UInt8) : List UInt8 → List (List UInt8)
  | [] => [acc.reverse]
  | b :: bs =>
    if b == sep then acc.reverse :: splitByByteAux sep [] bs
    else splitByByteAux sep (b :: acc) bs

def splitByByte (sep : UInt8) (bs : List UInt8) : List (List UInt8) :=
  splitByByteAux sep [] bs

def joinWith (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep :: joinWith sep xs

def splitPathIntoSegments (path : List UInt8) : Option (List (List UInt8)) :=
  let trimmed := path.dropWhile (· == 47)
  if trimmed.isEmpty then some []
  else
    let segs := splitByByte 47 trimmed
    if segs.length > requestMaximumPathPartCount then none
    else some segs

def parseRequestTarget (target : List UInt8) : Option TargetParse :=
  if target.head? != some 47 || !target.all isGraph then none
  else
    let (targetPath, queryString, hasQuery) :=
      match findFirstByte 63 target with
      | some q => (target.take q, target.drop (q + 1), true)
      | none => (target, [], false)
    match splitPathIntoSegments targetPath with
    | none => none
    | some segs =>
      some {
        targetPath := targetPath
        queryString := queryString
        hasQuery := hasQuery
        pathParts := segs
        pathPartCount := segs.length
      }

def versionBytes : HttpVersion → List UInt8
  | .http10 => http10Bytes
  | .http11 => http11Bytes

def parseRequestLine (line : List UInt8) : Option ParsedRequestLine :=
  match splitByByte 32 line with
  | [method, targetBytes, versionRaw] =>
    if !isTextToken method then none
    else
      let ver? :=
        if versionRaw == http10Bytes then some HttpVersion.http10
        else if versionRaw == http11Bytes then some HttpVersion.http11
        else none
      match ver? with
      | none => none
      | some ver =>
        match parseRequestTarget targetBytes with
        | none => none
        | some tp => some { method := method, target := tp, version := ver }
  | _ => none

theorem findFirstByte_ne_head_ge_one (t b : UInt8) (tail : List UInt8) (hb : b ≠ t) :
    (findFirstByte t (b :: tail)).getD (b :: tail).length ≥ 1 := by
  simp [findFirstByte, hb]

def parseHeaderLinesAux (rest : List UInt8) (acc : List HeaderPair) : Option (List HeaderPair) :=
  match rest with
  | [] => some acc.reverse
  | b :: tail =>
    if _hb10 : b == 10 then
      parseHeaderLinesAux tail acc
    else if _hb13 : b == 13 then
      none
    else if isBlank b then
      none
    else
      let lineLen := (findFirstByte 13 (b :: tail)).getD (b :: tail).length
      let line := (b :: tail).take lineLen
      let after := (b :: tail).drop lineLen
      match findFirstByte 58 line with
      | none => none
      | some cIdx =>
        let name := line.take cIdx
        let rawVal := line.drop (cIdx + 1)
        if !isTextToken name then none
        else if acc.length ≥ requestMaximumHeaderCount then none
        else parseHeaderLinesAux (after.drop 1) ({ name := name, value := trimOws rawVal } :: acc)
termination_by rest.length
decreasing_by
  · simp
  · have hne13 : b ≠ 13 := by intro heq; subst heq; contradiction
    have _h_len : lineLen ≥ 1 := findFirstByte_ne_head_ge_one 13 b tail hne13
    simp only [List.length_drop, List.length_cons]
    omega

def parseHeaderLines (head : List UInt8) (lineStart : Nat) : Option (List HeaderPair) :=
  parseHeaderLinesAux (head.drop lineStart) []

def countHeader (headers : List HeaderPair) (name : List UInt8) : Nat :=
  (headers.filter (fun p => eqIgnoreCase p.name name)).length

def getHeader (headers : List HeaderPair) (name : List UInt8) : List UInt8 :=
  match headers.find? (fun p => eqIgnoreCase p.name name) with
  | some p => p.value
  | none => []

def validSingletonHeaders (ver : HttpVersion) (headers : List HeaderPair) : Bool :=
  countHeader headers clHeaderName ≤ 1 &&
  countHeader headers teHeaderName ≤ 1 &&
  let hostCount := countHeader headers hostHeaderName
  hostCount ≤ 1 && (hostCount == 1 || ver == .http10)

def listCarriesToken (commas token : List UInt8) : Bool :=
  (splitByByte 44 commas).any (fun item => eqIgnoreCase (trimOws item) token)

def decideKeepAlive (ver : HttpVersion) (headers : List HeaderPair) : Bool :=
  let conns := (headers.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)
  if conns.any (fun c => listCarriesToken c closeBytes) then false
  else if conns.any (fun c => listCarriesToken c keepAliveBytes) then true
  else ver == .http11

def parseHead (sectionBytes : List UInt8) : Option ParsedHead :=
  if !noStrayControlByte sectionBytes then none
  else
    let reqLineEnd := (findFirstByte 13 sectionBytes).getD sectionBytes.length
    match parseRequestLine (sectionBytes.take reqLineEnd) with
    | none => none
    | some rl =>
      match parseHeaderLines sectionBytes (reqLineEnd + 1) with
      | none => none
      | some hs =>
        if !validSingletonHeaders rl.version hs then none
        else
          let ka := decideKeepAlive rl.version hs
          some { reqLine := rl, headers := hs, keepAlive := ka }

def parseDecDigits (bs : List UInt8) (acc : Nat) : Nat :=
  match bs with
  | [] => acc
  | b :: rest => parseDecDigits rest (acc * 10 + (b.toNat - 48))

def parseContentLength (bs : List UInt8) : Option Int :=
  if bs.isEmpty || !bs.all isDigit then none
  else
    let n := parseDecDigits bs 0
    if n ≤ int64Max.toNat then some (Int.ofNat n) else none

def hexDigitVal (b : UInt8) : Nat :=
  if 48 ≤ b && b ≤ 57 then b.toNat - 48
  else if 65 ≤ b && b ≤ 70 then b.toNat - 55
  else if 97 ≤ b && b ≤ 102 then b.toNat - 87
  else 0

def parseHexDigits (bs : List UInt8) (acc : Nat) : Nat :=
  match bs with
  | [] => acc
  | b :: rest => parseHexDigits rest (acc * 16 + hexDigitVal b)

def parseChunkSize (line : List UInt8) : Option Int :=
  let digitIdx := (findFirstByte 59 line).getD line.length
  if digitIdx == 0 then none
  else
    let hexSpan := line.take digitIdx
    if !hexSpan.all isXdigit then none
    else
      let n := parseHexDigits hexSpan 0
      if n > int64Max.toNat then none
      else if (n / 16) > theChunkSizeSanityBound.toNat then none
      else
        let ext := line.drop digitIdx
        if ext.any (fun b => b != 9 && isCntrl b) then none
        else some (Int.ofNat n)

def takeLine (rest : List UInt8) : Option (List UInt8 × List UInt8) :=
  match findFirstByte 13 rest with
  | none => none
  | some lineEnd =>
    if lineEnd > requestMaximumLineByteCount then none
    else if rest.length < lineEnd + 2 then none
    else if rest[lineEnd + 1]? != some 10 then none
    else some (rest.take lineEnd, rest.drop (lineEnd + 2))

theorem takeLine_drop_lt {rest line afterLine : List UInt8}
    (h : takeLine rest = some (line, afterLine)) : afterLine.length + 2 ≤ rest.length := by
  unfold takeLine at h
  cases h13 : findFirstByte 13 rest with
  | none => simp [h13] at h
  | some lineEnd =>
    simp [h13] at h
    rcases h with ⟨_, _, _, _, rfl⟩
    rw [List.length_drop]
    omega

def readTrailers (rest : List UInt8) (body : List UInt8) (count bytesTotal : Nat) : BodyReadOutcome :=
  match _htl : takeLine rest with
  | none => .malformed
  | some (line, afterLine) =>
    if line.isEmpty then .ok body afterLine
    else if !noStrayControlByte line then .malformed
    else
      let newCount := count + 1
      let newBytes := bytesTotal + line.length
      if newBytes > requestMaximumTrailerSectionByteCount then .tooLarge
      else if newCount > requestMaximumTrailerCount then .malformed
      else readTrailers afterLine body newCount newBytes
termination_by rest.length
decreasing_by
  have hdrop := takeLine_drop_lt _htl
  omega

def readContentLengthBody (tail : List UInt8) (maxBody : Nat) (clVal : List UInt8) : BodyReadOutcome :=
  match parseContentLength clVal with
  | none => .malformed
  | some cl =>
    let clNat := cl.toNat
    if clNat > maxBody then .tooLarge
    else if tail.length < clNat then .malformed
    else .ok (tail.take clNat) (tail.drop clNat)

def readChunks (rest : List UInt8) (maxBody : Nat) (accBody : List UInt8) (totalBody : Nat) : BodyReadOutcome :=
  match _htl : takeLine rest with
  | none => .malformed
  | some (line, afterLine) =>
    match parseChunkSize line with
    | none => .malformed
    | some chunkSz =>
      if chunkSz == 0 then
        readTrailers afterLine accBody 0 0
      else
        let szNat := chunkSz.toNat
        let newTotal := totalBody + szNat
        if newTotal > maxBody then .tooLarge
        else if afterLine.length < szNat + 2 then .malformed
        else
          let chunkData := afterLine.take szNat
          let afterData := afterLine.drop szNat
          match _had : afterData with
          | 13 :: 10 :: nextRest =>
            readChunks nextRest maxBody (accBody ++ chunkData) newTotal
          | _ => .malformed
termination_by rest.length
decreasing_by
  have h1 := takeLine_drop_lt _htl
  have h2 : nextRest.length < afterLine.length := by
    have hlen : (afterLine.drop szNat).length = 2 + nextRest.length := by
      change afterData.length = _
      rw [_had]
      simp
      omega
    rw [List.length_drop] at hlen
    omega
  omega

def readChunkedBody (tail : List UInt8) (maxBody : Nat) : BodyReadOutcome :=
  readChunks tail maxBody [] 0

def readMessageBody (tail : List UInt8) (maxBody : Nat) (head : ParsedHead) : BodyReadOutcome :=
  let hasTE := countHeader head.headers teHeaderName > 0
  let hasCL := countHeader head.headers clHeaderName > 0
  if hasTE then
    if hasCL || head.reqLine.version != .http11 then .malformed
    else if !eqIgnoreCase (getHeader head.headers teHeaderName) chunkedBytes then .malformed
    else readChunkedBody tail maxBody
  else if hasCL then
    readContentLengthBody tail maxBody (getHeader head.headers clHeaderName)
  else
    .ok [] tail

def readRequest (bytes : List UInt8) (maxBody : Nat) : ParseResult :=
  match readHeaderSection bytes with
  | .error r => .error r
  | .ok sectionEnd =>
    let sectionBytes := bytes.take sectionEnd
    match parseHead sectionBytes with
    | none => .error .none
    | some head =>
      let tail := bytes.drop (sectionEnd + 4)
      match readMessageBody tail maxBody head with
      | .malformed => .error .none
      | .tooLarge => .error .bodyTooLarge
      | .ok body remaining =>
        let consumed := bytes.length - remaining.length
        .ok {
          method := head.reqLine.method
          targetPath := head.reqLine.target.targetPath
          queryString := head.reqLine.target.queryString
          hasQuery := head.reqLine.target.hasQuery
          version := head.reqLine.version
          pathPartCount := head.reqLine.target.pathPartCount
          headers := head.headers
          keepAlive := head.keepAlive
          body := body
          headEnd := sectionEnd
          consumed := consumed
        }

-- ============================================================
-- 4. Declarative Specifications (independent of loops)
-- ============================================================

def NoStrayControlSpec (bs : List UInt8) : Prop :=
  ∀ (i : Nat) (hi : i < bs.length),
    let b := bs[i]
    b = 9 ∨
    (b = 13 ∧ ∃ (_ : i + 1 < bs.length), bs[i + 1] = 10) ∨
    (b = 10 ∧ ∃ (_ : 0 < i), bs[i - 1] = 13) ∨
    isCntrl b = false

def IsTokenSpec (bs : List UInt8) : Prop :=
  bs ≠ [] ∧ ∀ b ∈ bs, isTokenByte b = true

def reconstructTarget (tp : TargetParse) : List UInt8 :=
  if tp.hasQuery then tp.targetPath ++ [63] ++ tp.queryString else tp.targetPath

def ValidTargetSpec (target : List UInt8) (tp : TargetParse) : Prop :=
  target.head? = some 47 ∧
  (∀ b ∈ target, isGraph b = true) ∧
  tp.pathPartCount = tp.pathParts.length ∧
  tp.pathPartCount ≤ requestMaximumPathPartCount ∧
  (if tp.hasQuery then
    tp.targetPath ++ [63] ++ tp.queryString = target ∧ (63 : UInt8) ∉ tp.targetPath
  else
    tp.targetPath = target ∧ tp.queryString = [] ∧ (63 : UInt8) ∉ target) ∧
  (let trimmed := tp.targetPath.dropWhile (· == 47)
   if trimmed.isEmpty then tp.pathParts = []
   else joinWith 47 tp.pathParts = trimmed ∧ ∀ seg ∈ tp.pathParts, (47 : UInt8) ∉ seg)

def ValidRequestLineSpec (line : List UInt8) (rl : ParsedRequestLine) : Prop :=
  IsTokenSpec rl.method ∧
  ValidTargetSpec (reconstructTarget rl.target) rl.target ∧
  line = rl.method ++ [32] ++ reconstructTarget rl.target ++ [32] ++ versionBytes rl.version

def ValidSingletonSpec (ver : HttpVersion) (hs : List HeaderPair) : Prop :=
  countHeader hs clHeaderName ≤ 1 ∧
  countHeader hs teHeaderName ≤ 1 ∧
  countHeader hs hostHeaderName ≤ 1 ∧
  (ver = .http11 → countHeader hs hostHeaderName = 1)

def ReqKeepAliveSpec (ver : HttpVersion) (hs : List HeaderPair) (ka : Bool) : Prop :=
  if ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value closeBytes = true then
    ka = false
  else if ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value keepAliveBytes = true then
    ka = true
  else
    ka = (ver == .http11)

def ReqBodyFramingSpec (bytes : List UInt8) (maxBody : Nat) (req : ParsedRequest) : Prop :=
  let tail := bytes.drop (req.headEnd + 4)
  if countHeader req.headers teHeaderName > 0 then
    req.version = .http11 ∧
    eqIgnoreCase (getHeader req.headers teHeaderName) chunkedBytes = true ∧
    readChunkedBody tail maxBody = .ok req.body (bytes.drop req.consumed)
  else if countHeader req.headers clHeaderName > 0 then
    ∃ cl : Nat,
      parseContentLength (getHeader req.headers clHeaderName) = some (Int.ofNat cl) ∧
      cl ≤ maxBody ∧
      req.body.length = cl ∧
      req.body = tail.take cl ∧
      req.consumed = req.headEnd + 4 + cl
  else
    req.body = [] ∧
    req.consumed = req.headEnd + 4

def ValidHeaderPairSpec (p : HeaderPair) : Prop :=
  IsTokenSpec p.name ∧ trimOws p.value = p.value

def SmugglingSafeSpec (bytes : List UInt8) (maxBody : Nat) (req : ParsedRequest) : Prop :=
  let sectionBytes := bytes.take req.headEnd
  let reqLineEnd := (findFirstByte 13 sectionBytes).getD req.headEnd
  countHeader req.headers clHeaderName ≤ 1 ∧
  countHeader req.headers teHeaderName ≤ 1 ∧
  ¬(countHeader req.headers clHeaderName > 0 ∧ countHeader req.headers teHeaderName > 0) ∧
  (countHeader req.headers teHeaderName > 0 →
    req.version = .http11 ∧ eqIgnoreCase (getHeader req.headers teHeaderName) chunkedBytes = true) ∧
  countHeader req.headers hostHeaderName ≤ 1 ∧
  (req.version = .http11 → countHeader req.headers hostHeaderName = 1) ∧
  NoStrayControlSpec sectionBytes ∧
  (∃ rl : ParsedRequestLine,
    ValidRequestLineSpec (sectionBytes.take reqLineEnd) rl ∧
    rl.method = req.method ∧
    rl.target.targetPath = req.targetPath ∧
    rl.target.queryString = req.queryString ∧
    rl.target.hasQuery = req.hasQuery ∧
    rl.target.pathPartCount = req.pathPartCount ∧
    rl.version = req.version) ∧
  (∀ p ∈ req.headers, ValidHeaderPairSpec p) ∧
  ReqKeepAliveSpec req.version req.headers req.keepAlive ∧
  req.headEnd ≤ requestMaximumHeaderSectionByteCount ∧
  req.headers.length ≤ requestMaximumHeaderCount ∧
  req.pathPartCount ≤ requestMaximumPathPartCount ∧
  req.body.length ≤ maxBody ∧
  ReqBodyFramingSpec bytes maxBody req ∧
  req.headEnd + 4 ≤ req.consumed ∧
  req.consumed ≤ bytes.length

-- ============================================================
-- 5. Theorems (>= 3 non-trivial theorems per modeled function)
-- ============================================================

-- --- Byte predicates ---

theorem isTokenByte_not_space_colon_ctl :
    ∀ b : UInt8, isTokenByte b = true →
      b ≠ 32 ∧ b ≠ 58 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 9 ∧ isBlank b = false ∧ isCntrl b = false := by
  decide

theorem isGraph_not_space_ctl :
    ∀ b : UInt8, isGraph b = true →
      b ≠ 32 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 9 ∧ isBlank b = false ∧ isCntrl b = false := by
  decide

theorem isDigit_isXdigit :
    ∀ b : UInt8, isDigit b = true → isXdigit b = true := by
  decide

theorem toUpperByte_idempotent :
    ∀ b : UInt8, toUpperByte (toUpperByte b) = toUpperByte b := by
  decide

theorem eqIgnoreCase_refl (a : List UInt8) : eqIgnoreCase a a = true := by
  simp [eqIgnoreCase]

theorem eqIgnoreCase_symm (a b : List UInt8) : eqIgnoreCase a b = eqIgnoreCase b a := by
  unfold eqIgnoreCase
  cases h1 : (a.map toUpperByte == b.map toUpperByte) <;>
  cases h2 : (b.map toUpperByte == a.map toUpperByte)
  · rfl
  · exfalso; rw [beq_iff_eq] at h2; rw [h2, beq_self_eq_true] at h1; contradiction
  · exfalso; rw [beq_iff_eq] at h1; rw [h1, beq_self_eq_true] at h2; contradiction
  · rfl

theorem eqIgnoreCase_trans {a b c : List UInt8}
    (h1 : eqIgnoreCase a b = true) (h2 : eqIgnoreCase b c = true) : eqIgnoreCase a c = true := by
  simp [eqIgnoreCase] at *
  exact h1.trans h2

-- --- findFirstByte ---

theorem findFirstByte_some_spec {t : UInt8} {bs : List UInt8} {i : Nat}
    (h : findFirstByte t bs = some i) :
    ∃ (hi : i < bs.length), bs[i] = t ∧ ∀ (j : Nat) (hj : j < i), bs[j] ≠ t := by
  induction bs generalizing i with
  | nil => simp [findFirstByte] at h
  | cons b rest ih =>
    simp [findFirstByte] at h
    split at h
    · next hbt =>
      have hi : i = 0 := by simpa using h.symm
      subst hi
      refine ⟨by simp, ?_, ?_⟩
      · simpa using hbt
      · intro j hj; omega
    · next hbt =>
      rcases Option.map_eq_some_iff.mp h with ⟨k, hk, hki⟩
      subst hki
      rcases ih hk with ⟨hklen, hkt, hkprev⟩
      refine ⟨by simp; omega, ?_, ?_⟩
      · simpa using hkt
      · intro j hj
        cases j with
        | zero => simpa using hbt
        | succ j' =>
          have hj' : j' < k := by omega
          simpa using hkprev j' hj'

theorem findFirstByte_none_spec {t : UInt8} {bs : List UInt8}
    (h : findFirstByte t bs = none) : ∀ b ∈ bs, b ≠ t := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b rest ih =>
    simp [findFirstByte] at h
    split at h
    · simp_all
    · next hbt =>
      have hrest : findFirstByte t rest = none := by simpa using h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbt
      · exact ih hrest x hx'

theorem findFirstByte_append_left {t : UInt8} (a b : List UInt8)
    (ha : ∀ x ∈ a, x ≠ t) :
    findFirstByte t (a ++ b) = (findFirstByte t b).map (· + a.length) := by
  induction a with
  | nil => simp [Option.map_id']
  | cons x xs ih =>
    have hxt : x ≠ t := ha x (by simp)
    have hxs : ∀ y ∈ xs, y ≠ t := fun y hy => ha y (by simp [hy])
    simp [findFirstByte, hxt, ih hxs]
    cases findFirstByte t b <;> simp [Nat.add_assoc]

theorem findFirstByte_take_prefix {t : UInt8} {bs : List UInt8} {i n : Nat}
    (h : findFirstByte t bs = some i) (hn : i < n) :
    findFirstByte t (bs.take n) = some i := by
  induction bs generalizing i n with
  | nil => simp [findFirstByte] at h
  | cons b rest ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp [findFirstByte] at h ⊢
      split at h
      · next hbt =>
        have : i = 0 := by simpa using h.symm
        subst this
        simp [hbt]
      · next hbt =>
        rcases Option.map_eq_some_iff.mp h with ⟨k, hk, hki⟩
        subst hki
        have hkn : k < n' := by omega
        simp [hbt, ih hk hkn]

-- --- noStrayControlByte ---

theorem noStrayControlByte_sound (bs : List UInt8)
    (h : noStrayControlByte bs = true) : NoStrayControlSpec bs := by
  intro i hi
  cases bs with
  | nil => simp at hi
  | cons b rest =>
    unfold noStrayControlByte at h
    by_cases hb13 : b = 13
    · subst hb13
      simp at h
      cases rest with
      | nil => simp at h
      | cons b2 tail =>
        by_cases hb2 : b2 = 10
        · subst hb2
          simp at h
          cases i with
          | zero => right; left; exact ⟨rfl, ⟨by simp, rfl⟩⟩
          | succ i1 =>
            cases i1 with
            | zero => right; right; left; exact ⟨rfl, ⟨by omega, rfl⟩⟩
            | succ i2 =>
              have hi2 : i2 < tail.length := by simp at hi; omega
              have hs := noStrayControlByte_sound tail h i2 hi2
              rcases hs with h9 | ⟨h13, ⟨h1, hnext⟩⟩ | ⟨h10, ⟨h0, hprev⟩⟩ | hnc
              · left; simpa using h9
              · right; left; refine ⟨by simpa using h13, ⟨by simp at *; omega, by simpa using hnext⟩⟩
              · right; right; left; refine ⟨by simpa using h10, ⟨by omega, ?_⟩⟩
                cases i2 with
                | zero => omega
                | succ k => simpa using hprev
              · right; right; right; simpa using hnc
        · simp [hb2] at h
    · by_cases hb10 : b = 10
      · subst hb10; simp at h
      · by_cases hb9 : b = 9
        · subst hb9
          simp at h
          cases i with
          | zero => left; rfl
          | succ i1 =>
            have hi1 : i1 < rest.length := by simp at hi; omega
            have hs := noStrayControlByte_sound rest h i1 hi1
            rcases hs with h9 | ⟨h13, ⟨h1, hnext⟩⟩ | ⟨h10, ⟨h0, hprev⟩⟩ | hnc
            · left; simpa using h9
            · right; left; refine ⟨by simpa using h13, ⟨by simp at *; omega, by simpa using hnext⟩⟩
            · right; right; left; refine ⟨by simpa using h10, ⟨by omega, ?_⟩⟩
              cases i1 with
              | zero => omega
              | succ k => simpa using hprev
            · right; right; right; simpa using hnc
        · simp [hb13, hb10, hb9] at h
          cases hct : isCntrl b
          · simp [hct] at h
            cases i with
            | zero => right; right; right; simpa using hct
            | succ i1 =>
              have hi1 : i1 < rest.length := by simp at hi; omega
              have hs := noStrayControlByte_sound rest h i1 hi1
              rcases hs with h9 | ⟨h13, ⟨h1, hnext⟩⟩ | ⟨h10, ⟨h0, hprev⟩⟩ | hnc
              · left; simpa using h9
              · right; left; refine ⟨by simpa using h13, ⟨by simp at *; omega, by simpa using hnext⟩⟩
              · right; right; left; refine ⟨by simpa using h10, ⟨by omega, ?_⟩⟩
                cases i1 with
                | zero => omega
                | succ k => simpa using hprev
              · right; right; right; simpa using hnc
          · simp [hct] at h
termination_by bs.length

theorem noStrayControlByte_complete (bs : List UInt8)
    (h : NoStrayControlSpec bs) : noStrayControlByte bs = true := by
  cases bs with
  | nil => simp [noStrayControlByte]
  | cons b rest =>
    unfold noStrayControlByte
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    by_cases hb13 : b = 13
    · subst hb13
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases h0 with h9 | ⟨_, ⟨h1, hnext⟩⟩ | ⟨h10, _⟩ | hnc
      · contradiction
      · cases rest with
        | nil => simp at h1
        | cons b2 tail =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hnext
          subst hnext
          apply noStrayControlByte_complete tail
          intro j hj
          have h2 := h (j + 2) (by simp; omega)
          simp only [List.getElem_cons_succ] at h2
          rcases h2 with h9 | ⟨h13', ⟨h1', hnext'⟩⟩ | ⟨h10', ⟨_, hprev'⟩⟩ | hnc'
          · left; exact h9
          · right; left; refine ⟨h13', ⟨by simp only [List.length_cons] at h1'; omega, by simpa using hnext'⟩⟩
          · right; right; left
            cases j with
            | zero =>
              simp at hprev'
            | succ k =>
              refine ⟨h10', ⟨by omega, ?_⟩⟩
              simpa using hprev'
          · right; right; right; exact hnc'
      · contradiction
      · have : isCntrl 13 = true := by decide
        rw [this] at hnc; contradiction
    · have hbe13 : (b == 13) = false := beq_false_of_ne hb13
      simp only [hbe13, Bool.false_eq_true, ↓reduceIte]
      by_cases hb10 : b = 10
      · subst hb10
        rcases h0 with h9 | ⟨h13, _⟩ | ⟨_, ⟨hgt, _⟩⟩ | hnc
        · contradiction
        · contradiction
        · omega
        · have : isCntrl 10 = true := by decide
          rw [this] at hnc; contradiction
      · have hbe10 : (b == 10) = false := beq_false_of_ne hb10
        simp only [hbe10, Bool.false_eq_true, ↓reduceIte]
        have tailSpec : NoStrayControlSpec rest := by
          intro j hj
          have h1 := h (j + 1) (by simp; omega)
          simp only [List.getElem_cons_succ] at h1
          rcases h1 with h9 | ⟨h13', ⟨h1', hnext'⟩⟩ | ⟨h10', ⟨_, hprev'⟩⟩ | hnc'
          · left; exact h9
          · right; left; refine ⟨h13', ⟨by simp only [List.length_cons] at h1'; omega, by simpa using hnext'⟩⟩
          · right; right; left
            cases j with
            | zero =>
              simp at hprev'
              exact absurd hprev' hb13
            | succ k =>
              refine ⟨h10', ⟨by omega, ?_⟩⟩
              simpa using hprev'
          · right; right; right; exact hnc'
        by_cases hb9 : b = 9
        · subst hb9
          simp only [beq_self_eq_true, ↓reduceIte]
          exact noStrayControlByte_complete rest tailSpec
        · have hbe9 : (b == 9) = false := beq_false_of_ne hb9
          simp only [hbe9, Bool.false_eq_true, ↓reduceIte]
          have hnc : isCntrl b = false := by
            rcases h0 with h9 | ⟨h13, _⟩ | ⟨h10, _⟩ | hnc
            · exact absurd h9 hb9
            · exact absurd h13 hb13
            · exact absurd h10 hb10
            · exact hnc
          simp only [hnc, Bool.false_eq_true, ↓reduceIte]
          exact noStrayControlByte_complete rest tailSpec
termination_by bs.length

theorem noStrayControlByte_iff_spec (bs : List UInt8) :
    noStrayControlByte bs = true ↔ NoStrayControlSpec bs :=
  ⟨noStrayControlByte_sound bs, noStrayControlByte_complete bs⟩

theorem noStrayControlByte_rejects_bare_cr (a b : List UInt8) (hb : b.head? ≠ some 10) :
    noStrayControlByte (a ++ 13 :: b) = false := by
  cases h : noStrayControlByte (a ++ 13 :: b) with
  | false => rfl
  | true =>
    have hs := noStrayControlByte_sound _ h a.length (by simp)
    have hat : (a ++ 13 :: b)[a.length]'(by simp) = 13 := by simp
    rw [hat] at hs
    rcases hs with h9 | ⟨_, ⟨h1, hnext⟩⟩ | ⟨h10, _⟩ | hnc
    · contradiction
    · cases b with
      | nil => simp at h1
      | cons x xs =>
        have hnx : (a ++ 13 :: x :: xs)[a.length + 1]'(by simp) = x := by
          simp [List.getElem_append_right]
        rw [hnx] at hnext
        subst hnext
        simp at hb
    · contradiction
    · have : isCntrl 13 = true := by decide
      rw [this] at hnc; contradiction

theorem noStrayControlByte_rejects_bare_lf (a b : List UInt8) (ha : a.getLast? ≠ some 13) :
    noStrayControlByte (a ++ 10 :: b) = false := by
  cases h : noStrayControlByte (a ++ 10 :: b) with
  | false => rfl
  | true =>
    have hs := noStrayControlByte_sound _ h a.length (by simp)
    have hat : (a ++ 10 :: b)[a.length]'(by simp) = 10 := by simp
    rw [hat] at hs
    rcases hs with h9 | ⟨h13, _⟩ | ⟨_, ⟨hgt, hprev⟩⟩ | hnc
    · contradiction
    · contradiction
    · cases a with
      | nil => simp at hgt
      | cons x xs =>
        have hidx : (x :: xs).length - 1 < (x :: xs).length := by simp
        have hlast : (x :: xs ++ 10 :: b)[(x :: xs).length - 1]'(by simp; omega) = (x :: xs).getLast (by simp) := by
          rw [List.getElem_append_left (by simp)]
          rw [List.getLast_eq_getElem]
        rw [hlast] at hprev
        rw [List.getLast?_eq_some_getLast (by simp)] at ha
        exact absurd (congrArg some hprev) ha
    · have : isCntrl 10 = true := by decide
      rw [this] at hnc; contradiction

theorem noStrayControlByte_rejects_nul_and_del (a b : List UInt8) :
    noStrayControlByte (a ++ 0 :: b) = false ∧ noStrayControlByte (a ++ 127 :: b) = false := by
  constructor
  · cases h : noStrayControlByte (a ++ 0 :: b) with
    | false => rfl
    | true =>
      have hs := noStrayControlByte_sound _ h a.length (by simp)
      have hat : (a ++ 0 :: b)[a.length]'(by simp) = 0 := by simp
      rw [hat] at hs
      rcases hs with h9 | ⟨h13, _⟩ | ⟨h10, _⟩ | hnc <;> first | contradiction | (have : isCntrl 0 = true := by decide; rw [this] at hnc; contradiction)
  · cases h : noStrayControlByte (a ++ 127 :: b) with
    | false => rfl
    | true =>
      have hs := noStrayControlByte_sound _ h a.length (by simp)
      have hat : (a ++ 127 :: b)[a.length]'(by simp) = 127 := by simp
      rw [hat] at hs
      rcases hs with h9 | ⟨h13, _⟩ | ⟨h10, _⟩ | hnc <;> first | contradiction | (have : isCntrl 127 = true := by decide; rw [this] at hnc; contradiction)

-- --- splitByByte & trimOws ---

theorem splitByByteAux_nonempty (sep : UInt8) (acc bs : List UInt8) :
    splitByByteAux sep acc bs ≠ [] := by
  induction bs generalizing acc with
  | nil => simp [splitByByteAux]
  | cons b rest ih =>
    simp [splitByByteAux]
    split
    · simp
    · exact ih _

theorem splitByByte_nonempty (sep : UInt8) (bs : List UInt8) :
    splitByByte sep bs ≠ [] :=
  splitByByteAux_nonempty sep [] bs

theorem splitByByteAux_no_sep (sep : UInt8) (acc bs : List UInt8) (hacc : sep ∉ acc) :
    ∀ p ∈ splitByByteAux sep acc bs, sep ∉ p := by
  induction bs generalizing acc with
  | nil =>
    intro p hp
    simp [splitByByteAux] at hp
    subst hp
    simpa using hacc
  | cons b rest ih =>
    intro p hp
    simp [splitByByteAux] at hp
    split at hp
    · rcases List.mem_cons.mp hp with rfl | hp'
      · simpa using hacc
      · exact ih [] (by simp) p hp'
    · next hne =>
      have hne' : sep ≠ b := fun heq => hne (by simp [heq])
      exact ih (b :: acc) (by simp [hne', hacc]) p hp

theorem splitByByte_no_sep (sep : UInt8) (bs : List UInt8) :
    ∀ p ∈ splitByByte sep bs, sep ∉ p :=
  splitByByteAux_no_sep sep [] bs (by simp)

theorem joinWith_cons_ne (sep : UInt8) (x : List UInt8) {xs : List (List UInt8)} (hxs : xs ≠ []) :
    joinWith sep (x :: xs) = x ++ sep :: joinWith sep xs := by
  cases xs with
  | nil => contradiction
  | cons y ys => rfl

theorem joinWith_splitByByteAux (sep : UInt8) (acc bs : List UInt8) :
    joinWith sep (splitByByteAux sep acc bs) = acc.reverse ++ bs := by
  induction bs generalizing acc with
  | nil => simp [splitByByteAux, joinWith]
  | cons b rest ih =>
    simp [splitByByteAux]
    split
    · next heq =>
      have hbeq : b = sep := by simpa using heq
      subst hbeq
      rw [joinWith_cons_ne b acc.reverse (splitByByteAux_nonempty b [] rest)]
      rw [ih []]
      simp
    · rw [ih]
      simp [List.append_assoc]

theorem joinWith_splitByByte (sep : UInt8) (bs : List UInt8) :
    joinWith sep (splitByByte sep bs) = bs := by
  simpa [splitByByte] using joinWith_splitByByteAux sep [] bs

theorem splitByByteAux_append (sep : UInt8) (acc a b : List UInt8) (ha : sep ∉ a) :
    splitByByteAux sep acc (a ++ sep :: b) = (acc.reverse ++ a) :: splitByByteAux sep [] b := by
  induction a generalizing acc with
  | nil => simp [splitByByteAux]
  | cons x xs ih =>
    have hx : x ≠ sep := fun heq => ha (by simp [heq])
    have hxs : sep ∉ xs := fun hmem => ha (by simp [hmem])
    simp [splitByByteAux, hx, ih (x :: acc) hxs]

theorem splitByByteAux_none (sep : UInt8) (acc a : List UInt8) (ha : sep ∉ a) :
    splitByByteAux sep acc a = [acc.reverse ++ a] := by
  induction a generalizing acc with
  | nil => simp [splitByByteAux]
  | cons x xs ih =>
    have hx : x ≠ sep := fun heq => ha (by simp [heq])
    have hxs : sep ∉ xs := fun hmem => ha (by simp [hmem])
    simp [splitByByteAux, hx, ih (x :: acc) hxs]

theorem splitByByte_unique (sep : UInt8) (ps : List (List UInt8))
    (hne : ps ≠ []) (hnosep : ∀ p ∈ ps, sep ∉ p) :
    splitByByte sep (joinWith sep ps) = ps := by
  induction ps with
  | nil => contradiction
  | cons p rest ih =>
    cases rest with
    | nil =>
      simp [joinWith, splitByByte]
      exact splitByByteAux_none sep [] p (hnosep p (by simp))
    | cons q qs =>
      have hne' : q :: qs ≠ [] := by simp
      have hno' : ∀ r ∈ q :: qs, sep ∉ r := fun r hr => hnosep r (by simp [hr])
      rw [joinWith_cons_ne sep p hne']
      unfold splitByByte
      rw [splitByByteAux_append sep [] p (joinWith sep (q :: qs)) (hnosep p (by simp))]
      simp only [List.reverse_nil, List.nil_append]
      congr 1
      exact ih hne' hno'

theorem length_dropWhile_le (p : UInt8 → Bool) (l : List UInt8) :
    (l.dropWhile p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    unfold List.dropWhile
    split <;> simp <;> omega

theorem trimOws_length_le (bs : List UInt8) : (trimOws bs).length ≤ bs.length := by
  unfold trimOws
  have h1 := length_dropWhile_le isOws bs
  have h2 := length_dropWhile_le isOws (bs.dropWhile isOws).reverse
  simp only [List.length_reverse] at h2 ⊢
  omega

theorem dropWhile_head_false (p : UInt8 → Bool) (l : List UInt8) {b : UInt8}
    (hb : (l.dropWhile p).head? = some b) : p b = false := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    unfold List.dropWhile at hb
    cases hpx : p x
    · simp [hpx] at hb
      subst hb
      exact hpx
    · simp [hpx] at hb
      exact ih hb

theorem dropWhile_idempotent_of_head (p : UInt8 → Bool) (l : List UInt8)
    (h : ∀ b, l.head? = some b → p b = false) :
    l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hx := h x (by simp)
    unfold List.dropWhile
    simp [hx]

theorem dropWhile_append_singleton_of_false (p : UInt8 → Bool) (a : List UInt8) {x : UInt8}
    (hx : p x = false) :
    (a ++ [x]).dropWhile p = a.dropWhile p ++ [x] := by
  induction a with
  | nil =>
    unfold List.dropWhile
    simp [hx]
  | cons y ys ih =>
    unfold List.dropWhile
    simp only [List.cons_append]
    split <;> simp [ih]

theorem dropWhile_reverse_head_false (p : UInt8 → Bool) (l : List UInt8)
    (h : ∀ b, l.head? = some b → p b = false) :
    ∀ b, (l.reverse.dropWhile p).reverse.head? = some b → p b = false := by
  intro b hb
  cases hl : l with
  | nil => simp [hl] at hb
  | cons x xs =>
    have hx : p x = false := h x (by rw [hl]; rfl)
    rw [hl, List.reverse_cons, dropWhile_append_singleton_of_false p xs.reverse hx,
        List.reverse_append] at hb
    simp at hb
    rw [← hb]
    exact hx

theorem trimOws_idempotent (bs : List UInt8) : trimOws (trimOws bs) = trimOws bs := by
  unfold trimOws
  have hl_front : ∀ b, (bs.dropWhile isOws).head? = some b → isOws b = false :=
    fun b hb => dropWhile_head_false isOws bs hb
  have hr_front : ∀ b, ((bs.dropWhile isOws).reverse.dropWhile isOws).reverse.head? = some b → isOws b = false :=
    dropWhile_reverse_head_false isOws (bs.dropWhile isOws) hl_front
  have hr_back : ∀ b, (((bs.dropWhile isOws).reverse.dropWhile isOws).reverse).reverse.head? = some b → isOws b = false := by
    intro b hb
    simp only [List.reverse_reverse] at hb
    exact dropWhile_head_false isOws (bs.dropWhile isOws).reverse hb
  rw [dropWhile_idempotent_of_head isOws _ hr_front]
  rw [dropWhile_idempotent_of_head isOws _ hr_back]
  rw [List.reverse_reverse]

-- --- readHeaderSection ---

theorem take_drop_take_eq {α : Type _} (l : List α) (i k m : Nat) (h : i + k ≤ m) :
    ((l.take m).drop i).take k = (l.drop i).take k := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem startsWithCRLFCRLF_iff (l : List UInt8) :
    startsWithCRLFCRLF l = true ↔ l.take 4 = [13, 10, 13, 10] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [startsWithCRLFCRLF]
  · simp [startsWithCRLFCRLF]
  · simp [startsWithCRLFCRLF]
  · simp [startsWithCRLFCRLF]
  · constructor
    · intro h
      unfold startsWithCRLFCRLF at h
      split at h <;> simp_all
    · intro h
      simp at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl

theorem findCRLFCRLF_some_spec {bs : List UInt8} {i : Nat}
    (h : findCRLFCRLF bs = some i) :
    i + 4 ≤ bs.length ∧ (bs.drop i).take 4 = [13, 10, 13, 10] ∧
    ∀ j < i, ¬startsWithCRLFCRLF (bs.drop j) := by
  induction bs generalizing i with
  | nil => simp [findCRLFCRLF] at h
  | cons b rest ih =>
    simp [findCRLFCRLF] at h
    split at h
    · next hs =>
      have hi : i = 0 := by simpa using h.symm
      subst hi
      have ht := (startsWithCRLFCRLF_iff _).mp hs
      have hlen : 4 ≤ (b :: rest).length := by
        have hm : min 4 (b :: rest).length = 4 := by
          rw [← List.length_take, ht]; rfl
        omega
      exact ⟨hlen, ht, fun j hj => by omega⟩
    · next hns =>
      rcases Option.map_eq_some_iff.mp h with ⟨k, hk, hki⟩
      subst hki
      rcases ih hk with ⟨hlen, htake, hprev⟩
      refine ⟨by simp; omega, ?_, ?_⟩
      · simpa using htake
      · intro j hj
        cases j with
        | zero => simpa using hns
        | succ j' => simpa using hprev j' (by omega)

theorem findCRLFCRLF_none_spec {bs : List UInt8}
    (h : findCRLFCRLF bs = none) :
    ∀ j, ¬startsWithCRLFCRLF (bs.drop j) := by
  induction bs with
  | nil => intro j; simp [startsWithCRLFCRLF]
  | cons b rest ih =>
    simp [findCRLFCRLF] at h
    split at h
    · contradiction
    · next hns =>
      have hrest : findCRLFCRLF rest = none := by simpa using h
      intro j
      cases j with
      | zero => simpa using hns
      | succ j' => simpa using ih hrest j'

theorem readHeaderSectionLoop_spec (bytes : List UInt8) (scanStart served : Nat)
    (hscan : scanStart ≤ min served bytes.length)
    (hstrad : scanStart = 0 ∨ scanStart + 3 ≤ min served bytes.length)
    (hno : ∀ j < scanStart, ¬startsWithCRLFCRLF ((bytes.take served).drop j))
    {endIdx : Nat}
    (hok : readHeaderSectionLoop bytes scanStart served = .ok endIdx) :
    endIdx ≤ requestMaximumHeaderSectionByteCount ∧
    endIdx + 4 ≤ bytes.length ∧
    (bytes.drop endIdx).take 4 = [13, 10, 13, 10] ∧
    (∀ j < endIdx, ¬startsWithCRLFCRLF (bytes.drop j)) ∧
    (findFirstByte 13 (bytes.take endIdx)).getD endIdx ≤ requestMaximumLineByteCount := by
  unfold readHeaderSectionLoop at hok
  dsimp at hok
  cases hf : findCRLFCRLF ((bytes.take served).drop scanStart) with
  | some foundOffset =>
    simp [hf] at hok
    by_cases hreq : (findFirstByte 13 (bytes.take served)).getD (scanStart + foundOffset) > requestMaximumLineByteCount
    · simp [hreq] at hok
    · by_cases hsec : scanStart + foundOffset > requestMaximumHeaderSectionByteCount
      · simp [hreq, hsec] at hok
      · simp [hreq, hsec] at hok
        subst hok
        have hreq_le : (findFirstByte 13 (bytes.take served)).getD (scanStart + foundOffset) ≤ requestMaximumLineByteCount := by omega
        have hsec_le : scanStart + foundOffset ≤ requestMaximumHeaderSectionByteCount := by omega
        rcases findCRLFCRLF_some_spec hf with ⟨hlen, htake, hprev⟩
        have hplen : (bytes.take served).length = min served bytes.length := List.length_take
        have h_end_le_pending : scanStart + foundOffset + 4 ≤ (bytes.take served).length := by
          rw [List.length_drop] at hlen; omega
        have h_end_le_bytes : scanStart + foundOffset + 4 ≤ bytes.length := by omega
        have htake_bytes : (bytes.drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
          have h1 : ((bytes.take served).drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
            simpa [List.drop_drop, Nat.add_comm] using htake
          rw [← take_drop_take_eq bytes (scanStart + foundOffset) 4 served (by omega)]
          exact h1
        have hno_bytes : ∀ j < scanStart + foundOffset, ¬startsWithCRLFCRLF (bytes.drop j) := by
          intro j hj hstarts
          have hj4 : j + 4 ≤ (bytes.take served).length := by omega
          have hstarts4 := (startsWithCRLFCRLF_iff _).mp hstarts
          have htake4 : ((bytes.take served).drop j).take 4 = [13, 10, 13, 10] := by
            rw [take_drop_take_eq bytes j 4 served (by omega)]
            exact hstarts4
          have hp : startsWithCRLFCRLF ((bytes.take served).drop j) = true :=
            (startsWithCRLFCRLF_iff _).mpr htake4
          by_cases hjscan : j < scanStart
          · exact hno j hjscan hp
          · have hsub : j - scanStart < foundOffset := by omega
            have hdrop : ((bytes.take served).drop scanStart).drop (j - scanStart) = (bytes.take served).drop j := by
              rw [List.drop_drop]; congr 1; omega
            rw [← hdrop] at hp
            exact hprev (j - scanStart) hsub hp
        have hline_le : (findFirstByte 13 (bytes.take (scanStart + foundOffset))).getD (scanStart + foundOffset) ≤ requestMaximumLineByteCount := by
          have hp13 : ((bytes.take served).drop (scanStart + foundOffset)).head? = some 13 := by
            have h1 : ((bytes.take served).drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
              simpa [List.drop_drop, Nat.add_comm] using htake
            cases hpd : (bytes.take served).drop (scanStart + foundOffset) with
            | nil => simp [hpd] at h1
            | cons x xs => simp [hpd] at h1; simp [h1.1]
          have htake_end : bytes.take (scanStart + foundOffset) = (bytes.take served).take (scanStart + foundOffset) := by
            rw [List.take_take]; congr 1; omega
          rw [htake_end]
          cases hf13 : findFirstByte 13 (bytes.take served) with
          | none =>
            have hnone := findFirstByte_none_spec hf13
            have hmem : (13 : UInt8) ∈ bytes.take served := by
              apply List.mem_of_getElem?
              rw [← List.head?_drop]
              exact hp13
            exact absurd rfl (hnone 13 hmem)
          | some r =>
            simp [hf13] at hreq_le
            by_cases hlt : r < scanStart + foundOffset
            · rw [findFirstByte_take_prefix hf13 hlt]
              simpa using hreq_le
            · rcases findFirstByte_some_spec hf13 with ⟨hrlen, hr13, hrmin⟩
              have hlt_p : scanStart + foundOffset < (bytes.take served).length := by omega
              have h13_at : (bytes.take served)[scanStart + foundOffset] = 13 := by
                have hpd := hp13
                rw [List.head?_drop, List.getElem?_eq_getElem hlt_p] at hpd
                simpa using hpd
              have hreq_eq : r = scanStart + foundOffset := by
                by_cases hgt : scanStart + foundOffset < r
                · exact absurd h13_at (hrmin (scanStart + foundOffset) hgt)
                · omega
              subst hreq_eq
              have hnone_take : findFirstByte 13 ((bytes.take served).take (scanStart + foundOffset)) = none := by
                cases hf_t : findFirstByte 13 ((bytes.take served).take (scanStart + foundOffset)) with
                | none => rfl
                | some k =>
                  rcases findFirstByte_some_spec hf_t with ⟨hklen, hk13, _⟩
                  have hklt : k < scanStart + foundOffset := by rw [List.length_take] at hklen; omega
                  have hpk : (bytes.take served)[k]'(by omega) = 13 := by
                    simpa [List.getElem_take] using hk13
                  exact absurd hpk (hrmin k hklt)
              rw [hnone_take]
              exact hreq_le
        exact ⟨hsec_le, h_end_le_bytes, htake_bytes, hno_bytes, hline_le⟩
  | none =>
    simp [hf] at hok
    by_cases hbig : min served bytes.length > requestMaximumHeaderSectionByteCount + 3
    · simp [hbig] at hok
    · by_cases hlt : served < bytes.length
      · simp [hbig, hlt] at hok
        let nextScan := if min served bytes.length > scanStart + 3 then min served bytes.length - 3 else scanStart
        let nextServed := min bytes.length (served + requestReadScratchByteCount)
        have hnext_scan : nextScan ≤ min nextServed bytes.length := by
          dsimp [nextScan, nextServed]
          split <;> omega
        have hnext_strad : nextScan = 0 ∨ nextScan + 3 ≤ min nextServed bytes.length := by
          dsimp [nextScan, nextServed]
          split
          · right; omega
          · rcases hstrad with rfl | hst
            · exact Or.inl rfl
            · exact Or.inr (by omega)
        have hno_next : ∀ j < nextScan, ¬startsWithCRLFCRLF ((bytes.take nextServed).drop j) := by
          intro j hj hstarts
          have h_none := findCRLFCRLF_none_spec hf
          have hplen : (bytes.take served).length = min served bytes.length := List.length_take
          have hj4 : j + 4 ≤ min served bytes.length := by
            by_cases hjscan : j < scanStart
            · rcases hstrad with rfl | hst
              · omega
              · omega
            · dsimp [nextScan] at hj
              split at hj <;> omega
          have hstarts4 := (startsWithCRLFCRLF_iff _).mp hstarts
          have htake4 : ((bytes.take served).drop j).take 4 = [13, 10, 13, 10] := by
            have hmin2 : j + 4 ≤ nextServed := by
              have : min served bytes.length ≤ nextServed := by dsimp [nextServed]; omega
              omega
            rw [take_drop_take_eq bytes j 4 served (by omega)]
            rw [← take_drop_take_eq bytes j 4 nextServed hmin2]
            exact hstarts4
          have hp : startsWithCRLFCRLF ((bytes.take served).drop j) = true :=
            (startsWithCRLFCRLF_iff _).mpr htake4
          by_cases hjscan : j < scanStart
          · exact hno j hjscan hp
          · have hdrop : ((bytes.take served).drop scanStart).drop (j - scanStart) = (bytes.take served).drop j := by
              rw [List.drop_drop]; congr 1; omega
            rw [← hdrop] at hp
            exact h_none (j - scanStart) hp
        exact readHeaderSectionLoop_spec bytes nextScan nextServed hnext_scan hnext_strad hno_next hok
      · simp [hbig, hlt] at hok
termination_by bytes.length - served
decreasing_by
  simp [requestReadScratchByteCount]
  omega

theorem readHeaderSection_bounds {bytes : List UInt8} {endIdx : Nat}
    (h : readHeaderSection bytes = .ok endIdx) :
    endIdx ≤ requestMaximumHeaderSectionByteCount ∧ endIdx + 4 ≤ bytes.length := by
  unfold readHeaderSection at h
  cases hbe : bytes.isEmpty with
  | true => simp [hbe] at h
  | false =>
    simp [hbe] at h
    have hs := readHeaderSectionLoop_spec bytes 0 (min bytes.length requestReadScratchByteCount) (by simp) (Or.inl rfl) (fun j hj => by omega) h
    exact ⟨hs.1, hs.2.1⟩

theorem readHeaderSection_delimiter {bytes : List UInt8} {endIdx : Nat}
    (h : readHeaderSection bytes = .ok endIdx) :
    (bytes.drop endIdx).take 4 = [13, 10, 13, 10] ∧
    ∀ j < endIdx, ¬startsWithCRLFCRLF (bytes.drop j) := by
  unfold readHeaderSection at h
  cases hbe : bytes.isEmpty with
  | true => simp [hbe] at h
  | false =>
    simp [hbe] at h
    have hs := readHeaderSectionLoop_spec bytes 0 (min bytes.length requestReadScratchByteCount) (by simp) (Or.inl rfl) (fun j hj => by omega) h
    exact ⟨hs.2.2.1, hs.2.2.2.1⟩

theorem readHeaderSection_line_ceiling {bytes : List UInt8} {endIdx : Nat}
    (h : readHeaderSection bytes = .ok endIdx) :
    (findFirstByte 13 (bytes.take endIdx)).getD endIdx ≤ requestMaximumLineByteCount := by
  unfold readHeaderSection at h
  cases hbe : bytes.isEmpty with
  | true => simp [hbe] at h
  | false =>
    simp [hbe] at h
    exact (readHeaderSectionLoop_spec bytes 0 (min bytes.length requestReadScratchByteCount) (by simp) (Or.inl rfl) (fun j hj => by omega) h).2.2.2.2

theorem readHeaderSection_empty : readHeaderSection [] = .error .none := by
  simp [readHeaderSection]

theorem readHeaderSectionChunkedLoop_schedule_independent
    (bytes : List UInt8) (chunks : List Nat) (scanStart served endIdx : Nat)
    (hscan : scanStart ≤ min served bytes.length)
    (hstrad : scanStart = 0 ∨ scanStart + 3 ≤ min served bytes.length)
    (hno : ∀ j < scanStart, ¬startsWithCRLFCRLF ((bytes.take served).drop j))
    (hend_le : endIdx ≤ requestMaximumHeaderSectionByteCount)
    (hend_bytes : endIdx + 4 ≤ bytes.length)
    (htake4 : (bytes.drop endIdx).take 4 = [13, 10, 13, 10])
    (hfirst : ∀ j < endIdx, ¬startsWithCRLFCRLF (bytes.drop j))
    (hline : (findFirstByte 13 (bytes.take endIdx)).getD endIdx ≤ requestMaximumLineByteCount)
    (hreach : served ≥ endIdx + 4 ∨ served + (chunks.foldl (fun acc c => acc + max c 1) 0) ≥ endIdx + 4) :
    readHeaderSectionChunkedLoop bytes chunks scanStart served = .ok endIdx := by
  induction chunks generalizing scanStart served with
  | nil =>
    have hserved_ge : endIdx + 4 ≤ served := by simp at hreach; omega
    have hplen : (bytes.take served).length = min served bytes.length := List.length_take
    have hmin_ge : endIdx + 4 ≤ (bytes.take served).length := by omega
    have htake_p : ((bytes.take served).drop endIdx).take 4 = [13, 10, 13, 10] := by
      rw [take_drop_take_eq bytes endIdx 4 served hserved_ge]
      exact htake4
    have hsw : startsWithCRLFCRLF ((bytes.take served).drop endIdx) = true :=
      (startsWithCRLFCRLF_iff _).mpr htake_p
    have he_ge_scan : scanStart ≤ endIdx := by
      by_cases h : scanStart ≤ endIdx
      · exact h
      · exfalso; exact hno endIdx (by omega) hsw
    have hfound_some : ∃ foundOffset, findCRLFCRLF ((bytes.take served).drop scanStart) = some foundOffset := by
      cases hf : findCRLFCRLF ((bytes.take served).drop scanStart) with
      | some f => exact ⟨f, rfl⟩
      | none =>
        exfalso
        have hdrop : ((bytes.take served).drop scanStart).drop (endIdx - scanStart) = (bytes.take served).drop endIdx := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hdrop] at hsw
        exact findCRLFCRLF_none_spec hf (endIdx - scanStart) hsw
    rcases hfound_some with ⟨foundOffset, hf⟩
    rcases findCRLFCRLF_some_spec hf with ⟨hlen, htake_f, hprev⟩
    have h1 : ((bytes.take served).drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
      simpa [List.drop_drop, Nat.add_comm] using htake_f
    have hlen_f : scanStart + foundOffset + 4 ≤ (bytes.take served).length := by
      rw [List.length_drop] at hlen; omega
    have htake_b : (bytes.drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
      rw [← take_drop_take_eq bytes (scanStart + foundOffset) 4 served (by omega)]
      exact h1
    have hsw_b : startsWithCRLFCRLF (bytes.drop (scanStart + foundOffset)) = true :=
      (startsWithCRLFCRLF_iff _).mpr htake_b
    have hge_end : endIdx ≤ scanStart + foundOffset := by
      by_cases h : endIdx ≤ scanStart + foundOffset
      · exact h
      · exfalso; exact hfirst (scanStart + foundOffset) (by omega) hsw_b
    have hle_end : scanStart + foundOffset ≤ endIdx := by
      by_cases h : scanStart + foundOffset ≤ endIdx
      · exact h
      · exfalso
        have hdrop : ((bytes.take served).drop scanStart).drop (endIdx - scanStart) = (bytes.take served).drop endIdx := by
          rw [List.drop_drop]; congr 1; omega
        rw [← hdrop] at hsw
        exact hprev (endIdx - scanStart) (by omega) hsw
    have heq : scanStart + foundOffset = endIdx := by omega
    have hline_p : (findFirstByte 13 (bytes.take served)).getD endIdx ≤ requestMaximumLineByteCount := by
      have hp13 : ((bytes.take served).drop endIdx).head? = some 13 := by
        cases hpd : (bytes.take served).drop endIdx with
        | nil => simp [hpd] at htake_p
        | cons x xs => simp [hpd] at htake_p; simp [htake_p.1]
      have htake_end : bytes.take endIdx = (bytes.take served).take endIdx := by
        rw [List.take_take]; congr 1; omega
      rw [htake_end] at hline
      cases hf13 : findFirstByte 13 (bytes.take served) with
      | none =>
        exfalso
        have hmem : (13 : UInt8) ∈ bytes.take served := by
          apply List.mem_of_getElem?
          rw [← List.head?_drop]
          exact hp13
        exact findFirstByte_none_spec hf13 13 hmem rfl
      | some r =>
        rcases findFirstByte_some_spec hf13 with ⟨hrlen, hr13, hrmin⟩
        have hlt_p : endIdx < (bytes.take served).length := by omega
        have h13_at : (bytes.take served)[endIdx]'hlt_p = 13 := by
          rw [List.head?_drop, List.getElem?_eq_getElem hlt_p] at hp13
          simpa using hp13
        have hr_le : r ≤ endIdx := by
          by_cases h : r ≤ endIdx
          · exact h
          · exfalso; exact hrmin endIdx (by omega) h13_at
        by_cases hlt : r < endIdx
        · have hft := findFirstByte_take_prefix hf13 hlt
          rw [hft] at hline
          simpa using hline
        · have hreq : r = endIdx := by omega
          subst hreq
          have hnone_t : findFirstByte 13 ((bytes.take served).take r) = none := by
            cases hft : findFirstByte 13 ((bytes.take served).take r) with
            | none => rfl
            | some k =>
              rcases findFirstByte_some_spec hft with ⟨hklen, hk13, _⟩
              have hklt : k < r := by rw [List.length_take] at hklen; omega
              have hpk : (bytes.take served)[k]'(by omega) = 13 := by
                simpa [List.getElem_take] using hk13
              exact absurd hpk (hrmin k hklt)
          rw [hnone_t] at hline
          simpa using hline
    unfold readHeaderSectionChunkedLoop
    dsimp
    rw [hf]
    simp [heq]
    have hnot_line : ¬((findFirstByte 13 (bytes.take served)).getD endIdx > requestMaximumLineByteCount) := by omega
    have hnot_sec : ¬(endIdx > requestMaximumHeaderSectionByteCount) := by omega
    simp [hnot_line, hnot_sec]
  | cons c rest ih =>
    unfold readHeaderSectionChunkedLoop
    dsimp
    cases hf : findCRLFCRLF ((bytes.take served).drop scanStart) with
    | some foundOffset =>
      rcases findCRLFCRLF_some_spec hf with ⟨hlen, htake_f, hprev⟩
      have hplen : (bytes.take served).length = min served bytes.length := List.length_take
      have h1 : ((bytes.take served).drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
        simpa [List.drop_drop, Nat.add_comm] using htake_f
      have hlen_f : scanStart + foundOffset + 4 ≤ (bytes.take served).length := by
        rw [List.length_drop] at hlen; omega
      have htake_b : (bytes.drop (scanStart + foundOffset)).take 4 = [13, 10, 13, 10] := by
        rw [← take_drop_take_eq bytes (scanStart + foundOffset) 4 served (by omega)]
        exact h1
      have hsw_b : startsWithCRLFCRLF (bytes.drop (scanStart + foundOffset)) = true :=
        (startsWithCRLFCRLF_iff _).mpr htake_b
      have hge_end : endIdx ≤ scanStart + foundOffset := by
        by_cases h : endIdx ≤ scanStart + foundOffset
        · exact h
        · exfalso; exact hfirst (scanStart + foundOffset) (by omega) hsw_b
      have hle_end : scanStart + foundOffset ≤ endIdx := by
        by_cases h : scanStart + foundOffset ≤ endIdx
        · exact h
        · exfalso
          have htake_p : ((bytes.take served).drop endIdx).take 4 = [13, 10, 13, 10] := by
            rw [take_drop_take_eq bytes endIdx 4 served (by omega)]
            exact htake4
          have hsw : startsWithCRLFCRLF ((bytes.take served).drop endIdx) = true :=
            (startsWithCRLFCRLF_iff _).mpr htake_p
          have he_ge_scan : scanStart ≤ endIdx := by
            by_cases h2 : scanStart ≤ endIdx
            · exact h2
            · exfalso; exact hno endIdx (by omega) hsw
          have hdrop : ((bytes.take served).drop scanStart).drop (endIdx - scanStart) = (bytes.take served).drop endIdx := by
            rw [List.drop_drop]; congr 1; omega
          rw [← hdrop] at hsw
          exact hprev (endIdx - scanStart) (by omega) hsw
      have heq : scanStart + foundOffset = endIdx := by omega
      have hline_p : (findFirstByte 13 (bytes.take served)).getD endIdx ≤ requestMaximumLineByteCount := by
        have htake_p : ((bytes.take served).drop endIdx).take 4 = [13, 10, 13, 10] := by
          rw [take_drop_take_eq bytes endIdx 4 served (by omega)]
          exact htake4
        have hp13 : ((bytes.take served).drop endIdx).head? = some 13 := by
          cases hpd : (bytes.take served).drop endIdx with
          | nil => simp [hpd] at htake_p
          | cons x xs => simp [hpd] at htake_p; simp [htake_p.1]
        have htake_end : bytes.take endIdx = (bytes.take served).take endIdx := by
          rw [List.take_take]; congr 1; omega
        rw [htake_end] at hline
        cases hf13 : findFirstByte 13 (bytes.take served) with
        | none =>
          exfalso
          have hmem : (13 : UInt8) ∈ bytes.take served := by
            apply List.mem_of_getElem?
            rw [← List.head?_drop]
            exact hp13
          exact findFirstByte_none_spec hf13 13 hmem rfl
        | some r =>
          rcases findFirstByte_some_spec hf13 with ⟨hrlen, hr13, hrmin⟩
          have hlt_p : endIdx < (bytes.take served).length := by omega
          have h13_at : (bytes.take served)[endIdx]'hlt_p = 13 := by
            rw [List.head?_drop, List.getElem?_eq_getElem hlt_p] at hp13
            simpa using hp13
          have hr_le : r ≤ endIdx := by
            by_cases h : r ≤ endIdx
            · exact h
            · exfalso; exact hrmin endIdx (by omega) h13_at
          by_cases hlt : r < endIdx
          · have hft := findFirstByte_take_prefix hf13 hlt
            rw [hft] at hline
            simpa using hline
          · have hreq : r = endIdx := by omega
            subst hreq
            have hnone_t : findFirstByte 13 ((bytes.take served).take r) = none := by
              cases hft : findFirstByte 13 ((bytes.take served).take r) with
              | none => rfl
              | some k =>
                rcases findFirstByte_some_spec hft with ⟨hklen, hk13, _⟩
                have hklt : k < r := by rw [List.length_take] at hklen; omega
                have hpk : (bytes.take served)[k]'(by omega) = 13 := by
                  simpa [List.getElem_take] using hk13
                exact absurd hpk (hrmin k hklt)
            rw [hnone_t] at hline
            simpa using hline
      simp only [heq]
      have hnot_line : ¬((findFirstByte 13 (bytes.take served)).getD endIdx > requestMaximumLineByteCount) := by omega
      have hnot_sec : ¬(endIdx > requestMaximumHeaderSectionByteCount) := by omega
      simp [hnot_line, hnot_sec]
    | none =>
      have hnot_ge : served < endIdx + 4 := by
        by_cases h : served < endIdx + 4
        · exact h
        · exfalso
          have hge' : endIdx + 4 ≤ served := by omega
          have hplen : (bytes.take served).length = min served bytes.length := List.length_take
          have hmin_ge : endIdx + 4 ≤ (bytes.take served).length := by omega
          have htake_p : ((bytes.take served).drop endIdx).take 4 = [13, 10, 13, 10] := by
            rw [take_drop_take_eq bytes endIdx 4 served hge']
            exact htake4
          have hsw : startsWithCRLFCRLF ((bytes.take served).drop endIdx) = true :=
            (startsWithCRLFCRLF_iff _).mpr htake_p
          by_cases hj : endIdx < scanStart
          · exact hno endIdx hj hsw
          · have hdrop : ((bytes.take served).drop scanStart).drop (endIdx - scanStart) = (bytes.take served).drop endIdx := by
              rw [List.drop_drop]; congr 1; omega
            rw [← hdrop] at hsw
            exact findCRLFCRLF_none_spec hf (endIdx - scanStart) hsw
      have hnot_big : ¬((bytes.take served).length > requestMaximumHeaderSectionByteCount + 3) := by
        rw [List.length_take]; omega
      have hlt_bytes : served < bytes.length := by omega
      simp only [hnot_big, hlt_bytes, ↓reduceIte]
      let nextScan := if (bytes.take served).length > scanStart + 3 then (bytes.take served).length - 3 else scanStart
      let nextServed := min bytes.length (served + max c 1)
      have hplen : (bytes.take served).length = min served bytes.length := List.length_take
      have hnext_scan : nextScan ≤ min nextServed bytes.length := by
        dsimp [nextScan, nextServed]; rw [hplen]; split <;> omega
      have hnext_strad : nextScan = 0 ∨ nextScan + 3 ≤ min nextServed bytes.length := by
        dsimp [nextScan, nextServed]; rw [hplen]
        split
        · right; omega
        · rcases hstrad with rfl | hst
          · exact Or.inl rfl
          · exact Or.inr (by omega)
      have hno_next : ∀ j < nextScan, ¬startsWithCRLFCRLF ((bytes.take nextServed).drop j) := by
        intro j hj hstarts
        have h_none := findCRLFCRLF_none_spec hf
        have hj4 : j + 4 ≤ min served bytes.length := by
          by_cases hjscan : j < scanStart
          · rcases hstrad with rfl | hst
            · omega
            · omega
          · dsimp [nextScan] at hj; rw [hplen] at hj; split at hj <;> omega
        have hstarts4 := (startsWithCRLFCRLF_iff _).mp hstarts
        have htake4' : ((bytes.take served).drop j).take 4 = [13, 10, 13, 10] := by
          have hmin2 : j + 4 ≤ nextServed := by
            dsimp [nextServed]; omega
          rw [take_drop_take_eq bytes j 4 served (by omega)]
          rw [← take_drop_take_eq bytes j 4 nextServed hmin2]
          exact hstarts4
        have hp : startsWithCRLFCRLF ((bytes.take served).drop j) = true :=
          (startsWithCRLFCRLF_iff _).mpr htake4'
        by_cases hjscan : j < scanStart
        · exact hno j hjscan hp
        · have hdrop : ((bytes.take served).drop scanStart).drop (j - scanStart) = (bytes.take served).drop j := by
            rw [List.drop_drop]; congr 1; omega
          rw [← hdrop] at hp
          exact h_none (j - scanStart) hp
      have hfold_step : ∀ (xs : List Nat) (init : Nat),
          xs.foldl (fun acc x => acc + max x 1) init = init + xs.foldl (fun acc x => acc + max x 1) 0 := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons y ys ih_xs =>
          intro init
          simp only [List.foldl_cons]
          rw [ih_xs (init + max y 1), ih_xs (0 + max y 1)]
          omega
      have hreach_next : nextServed ≥ endIdx + 4 ∨
          nextServed + rest.foldl (fun acc x => acc + max x 1) 0 ≥ endIdx + 4 := by
        have hf_eq := hfold_step rest (max c 1)
        simp only [List.foldl_cons, Nat.zero_add] at hreach
        dsimp [nextServed]
        omega
      exact ih nextScan nextServed hnext_scan hnext_strad hno_next hreach_next

theorem readHeaderSectionChunked_schedule_independent
    (bytes : List UInt8) (chunks : List Nat) (c : Nat) (rest : List Nat)
    (hchunks : chunks = c :: rest)
    (hres : readHeaderSection bytes = .ok endIdx)
    (hsum : chunks.foldl (fun acc x => acc + max x 1) 0 ≥ endIdx + 4) :
    readHeaderSectionChunked bytes chunks = .ok endIdx := by
  subst hchunks
  have hbe : bytes.isEmpty = false := by
    cases h : bytes.isEmpty with
    | false => rfl
    | true =>
      have : bytes = [] := List.isEmpty_iff.mp h
      subst this
      simp [readHeaderSection] at hres
  have hb := readHeaderSection_bounds hres
  have hd := readHeaderSection_delimiter hres
  have hl := readHeaderSection_line_ceiling hres
  unfold readHeaderSectionChunked
  simp only [hbe, Bool.false_eq_true, ↓reduceIte]
  have hfold_step : ∀ (xs : List Nat) (init : Nat),
      xs.foldl (fun acc x => acc + max x 1) init = init + xs.foldl (fun acc x => acc + max x 1) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons y ys ih_xs =>
      intro init
      simp only [List.foldl_cons]
      rw [ih_xs (init + max y 1), ih_xs (0 + max y 1)]
      omega
  simp only [List.foldl_cons, Nat.zero_add] at hsum
  rw [hfold_step rest] at hsum
  have hreach : min bytes.length (max c 1) ≥ endIdx + 4 ∨
      min bytes.length (max c 1) + rest.foldl (fun acc x => acc + max x 1) 0 ≥ endIdx + 4 := by
    omega
  exact readHeaderSectionChunkedLoop_schedule_independent bytes rest 0 (min bytes.length (max c 1)) endIdx
    (Nat.zero_le _) (Or.inl rfl) (fun _ hj => by omega) hb.1 hb.2 hd.1 hd.2 hl hreach

-- --- parseRequestTarget ---

theorem take_cons_drop_of_getElem {α : Type _} (l : List α) (i : Nat) (h : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
      congr 1
      exact ih i' (by simp at h; omega)

theorem splitPathIntoSegments_spec {path : List UInt8} {segs : List (List UInt8)}
    (hs : splitPathIntoSegments path = some segs) :
    segs.length ≤ requestMaximumPathPartCount ∧
    (let trimmed := path.dropWhile (· == 47)
     if trimmed.isEmpty then segs = []
     else joinWith 47 segs = trimmed ∧ ∀ seg ∈ segs, (47 : UInt8) ∉ seg) := by
  unfold splitPathIntoSegments at hs
  dsimp at hs ⊢
  split at hs
  · next he =>
    simp at hs
    subst hs
    simp [he]
  · next hne =>
    split at hs
    · contradiction
    · simp at hs
      subst hs
      simp [hne]
      exact ⟨by omega, joinWith_splitByByte 47 _, splitByByte_no_sep 47 _⟩

theorem parseRequestTarget_valid_spec {t : List UInt8} {tp : TargetParse}
    (h : parseRequestTarget t = some tp) : ValidTargetSpec t tp := by
  unfold parseRequestTarget at h
  by_cases hbad : t.head? != some 47 || !t.all isGraph
  · simp [hbad] at h
  · simp [hbad] at h
    rcases (by simpa using hbad : t.head? = some 47 ∧ t.all isGraph = true) with ⟨hhead, hgraph_b⟩
    have hgraph : ∀ b ∈ t, isGraph b = true := List.all_eq_true.mp hgraph_b
    cases hq : findFirstByte 63 t with
    | none =>
      simp [hq] at h
      cases hs : splitPathIntoSegments t with
      | none => simp [hs] at h
      | some segs =>
        simp [hs] at h
        subst h
        have hsp := splitPathIntoSegments_spec hs
        refine ⟨hhead, hgraph, rfl, hsp.1, ?_, hsp.2⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial, fun hm => absurd rfl (findFirstByte_none_spec hq 63 hm)⟩
    | some q =>
      simp [hq] at h
      cases hs : splitPathIntoSegments (t.take q) with
      | none => simp [hs] at h
      | some segs =>
        simp [hs] at h
        subst h
        rcases findFirstByte_some_spec hq with ⟨hqlen, hq_at, hqprev⟩
        have hsp := splitPathIntoSegments_spec hs
        refine ⟨hhead, hgraph, rfl, hsp.1, ?_, hsp.2⟩
        simp only [↓reduceIte]
        constructor
        · have hfull := take_cons_drop_of_getElem t q hqlen
          rw [hq_at] at hfull
          simpa [List.append_assoc] using hfull.symm
        · intro hmem
          rcases List.getElem_of_mem hmem with ⟨k, hk, hk63⟩
          have hklt : k < q := by rw [List.length_take] at hk; omega
          have htk : t[k]'(by omega) = 63 := by simpa [List.getElem_take] using hk63
          exact absurd htk (hqprev k hklt)

theorem parseRequestTarget_reconstruct {t : List UInt8} {tp : TargetParse}
    (h : parseRequestTarget t = some tp) : reconstructTarget tp = t := by
  have hs := parseRequestTarget_valid_spec h
  rcases hs with ⟨_, _, _, _, hq, _⟩
  unfold reconstructTarget
  cases hq_b : tp.hasQuery <;> simp [hq_b] at hq ⊢
  · exact hq.1
  · exact hq.1

theorem parseRequestTarget_rejects_bad_byte {t : List UInt8} {b : UInt8}
    (hb : b ∈ t) (hng : isGraph b = false) : parseRequestTarget t = none := by
  unfold parseRequestTarget
  have hall : t.all isGraph = false := by
    cases ha : t.all isGraph with
    | false => rfl
    | true =>
      have := List.all_eq_true.mp ha b hb
      rw [hng] at this
      contradiction
  simp [hall]

-- --- parseRequestLine ---

theorem parseRequestLine_sound {line : List UInt8} {rl : ParsedRequestLine}
    (h : parseRequestLine line = some rl) : ValidRequestLineSpec line rl := by
  unfold parseRequestLine at h
  cases hsp : splitByByte 32 line with
  | nil => exact absurd hsp (splitByByte_nonempty 32 line)
  | cons m r1 =>
    cases r1 with
    | nil => simp [hsp] at h
    | cons t r2 =>
      cases r2 with
      | nil => simp [hsp] at h
      | cons v r3 =>
        cases r3 with
        | cons _ _ => simp [hsp] at h
        | nil =>
          simp [hsp] at h
          by_cases htok : isTextToken m
          · have hm_spec : IsTokenSpec m := by
              unfold isTextToken at htok
              simp at htok
              exact htok
            by_cases hv10 : v = http10Bytes
            · subst hv10
              simp [htok] at h
              cases ht : parseRequestTarget t with
              | none => simp [ht] at h
              | some tp =>
                simp [ht] at h
                subst h
                have hrec : reconstructTarget tp = t := parseRequestTarget_reconstruct ht
                have htp_spec : ValidTargetSpec (reconstructTarget tp) tp := by
                  rw [hrec]; exact parseRequestTarget_valid_spec ht
                have hjoin : line = m ++ [32] ++ t ++ [32] ++ http10Bytes := by
                  have hj := joinWith_splitByByte 32 line
                  rw [hsp] at hj
                  simpa [joinWith, List.append_assoc] using hj.symm
                refine ⟨hm_spec, htp_spec, ?_⟩
                rw [hrec, versionBytes]
                exact hjoin
            · by_cases hv11 : v = http11Bytes
              · subst hv11
                have h1011 : http11Bytes ≠ http10Bytes := by decide
                simp [htok, h1011] at h
                cases ht : parseRequestTarget t with
                | none => simp [ht] at h
                | some tp =>
                  simp [ht] at h
                  subst h
                  have hrec : reconstructTarget tp = t := parseRequestTarget_reconstruct ht
                  have htp_spec : ValidTargetSpec (reconstructTarget tp) tp := by
                    rw [hrec]; exact parseRequestTarget_valid_spec ht
                  have hjoin : line = m ++ [32] ++ t ++ [32] ++ http11Bytes := by
                    have hj := joinWith_splitByByte 32 line
                    rw [hsp] at hj
                    simpa [joinWith, List.append_assoc] using hj.symm
                  refine ⟨hm_spec, htp_spec, ?_⟩
                  rw [hrec, versionBytes]
                  exact hjoin
              · simp [htok, hv10, hv11] at h
          · simp [htok] at h

theorem parseRequestLine_unique_raw {line1 line2 : List UInt8} {rl : ParsedRequestLine}
    (h1 : parseRequestLine line1 = some rl) (h2 : parseRequestLine line2 = some rl) :
    line1 = line2 := by
  have s1 := parseRequestLine_sound h1
  have s2 := parseRequestLine_sound h2
  rw [s1.2.2, s2.2.2]

theorem parseRequestLine_rejects_wrong_part_count {line : List UInt8}
    (hne : (splitByByte 32 line).length ≠ 3) : parseRequestLine line = none := by
  unfold parseRequestLine
  cases hsp : splitByByte 32 line with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil => rfl
    | cons b r2 =>
      cases r2 with
      | nil => rfl
      | cons c r3 =>
        cases r3 with
        | nil => simp [hsp] at hne
        | cons _ _ => rfl

-- --- parseHeaderLines ---

theorem parseHeaderLinesAux_invariants :
    ∀ (rest : List UInt8) (acc hs : List HeaderPair),
      acc.length ≤ requestMaximumHeaderCount →
      (∀ p ∈ acc, IsTokenSpec p.name ∧ trimOws p.value = p.value) →
      parseHeaderLinesAux rest acc = some hs →
      hs.length ≤ requestMaximumHeaderCount ∧
      ∀ p ∈ hs, IsTokenSpec p.name ∧ trimOws p.value = p.value
  | [], acc, hs, hacc_len, hacc_valid, h => by
    unfold parseHeaderLinesAux at h
    simp at h
    subst h
    exact ⟨by simp; exact hacc_len, fun p hp => hacc_valid p (by simpa using hp)⟩
  | b :: tail, acc, hs, hacc_len, hacc_valid, h => by
    unfold parseHeaderLinesAux at h
    dsimp at h
    by_cases hb10 : b == 10
    · simp [hb10] at h
      exact parseHeaderLinesAux_invariants tail acc hs hacc_len hacc_valid h
    · by_cases hb13 : b == 13
      · simp [hb10, hb13] at h
      · by_cases hbl : isBlank b
        · simp [hb10, hb13, hbl] at h
        · simp only [hb10, hb13, hbl, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · contradiction
          · rename_i cIdx _hf58
            split at h
            · contradiction
            · rename_i hntok
              split at h
              · contradiction
              · rename_i hlen_lt
                simp only [Bool.not_eq_true'] at hntok
                have hpair_valid : IsTokenSpec (List.take cIdx (List.take ((findFirstByte 13 (b :: tail)).getD (tail.length + 1)) (b :: tail))) ∧
                    trimOws (trimOws (List.drop (cIdx + 1) (List.take ((findFirstByte 13 (b :: tail)).getD (tail.length + 1)) (b :: tail)))) =
                    trimOws (List.drop (cIdx + 1) (List.take ((findFirstByte 13 (b :: tail)).getD (tail.length + 1)) (b :: tail))) := by
                  constructor
                  · unfold isTextToken at hntok
                    simp [IsTokenSpec] at hntok ⊢
                    exact ⟨⟨hntok.1, hntok.2.1⟩, hntok.2.2⟩
                  · exact trimOws_idempotent _
                let newLine := List.take ((findFirstByte 13 (b :: tail)).getD (tail.length + 1)) (b :: tail)
                let newPair : HeaderPair := {
                  name := newLine.take cIdx
                  value := trimOws (newLine.drop (cIdx + 1))
                }
                have hnew_len : (newPair :: acc).length ≤ requestMaximumHeaderCount := by
                  simp; omega
                have hnew_valid : ∀ p ∈ (newPair :: acc), IsTokenSpec p.name ∧ trimOws p.value = p.value := by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hpair_valid
                  · exact hacc_valid p hp'
                have hne13 : b ≠ 13 := fun heq => hb13 (by simp [heq])
                have _h_len_ge : (findFirstByte 13 (b :: tail)).getD (b :: tail).length ≥ 1 :=
                  findFirstByte_ne_head_ge_one 13 b tail hne13
                exact parseHeaderLinesAux_invariants
                  ((List.drop ((findFirstByte 13 (b :: tail)).getD (b :: tail).length) (b :: tail)).drop 1) (newPair :: acc) hs hnew_len hnew_valid h
termination_by rest => rest.length
decreasing_by
  · simp
  · simp only [List.length_drop, List.length_cons]
    omega

theorem parseHeaderLines_ceiling {head : List UInt8} {start : Nat} {hs : List HeaderPair}
    (h : parseHeaderLines head start = some hs) : hs.length ≤ requestMaximumHeaderCount :=
  (parseHeaderLinesAux_invariants (head.drop start) [] hs (by simp [requestMaximumHeaderCount]) (fun _ hp => by cases hp) h).1

theorem parseHeaderLines_valid_pairs {head : List UInt8} {start : Nat} {hs : List HeaderPair}
    (h : parseHeaderLines head start = some hs) :
    ∀ p ∈ hs, IsTokenSpec p.name ∧ trimOws p.value = p.value :=
  (parseHeaderLinesAux_invariants (head.drop start) [] hs (by simp [requestMaximumHeaderCount]) (fun _ hp => by cases hp) h).2

theorem parseHeaderLinesAux_rejects_obs_fold {b : UInt8} {tail : List UInt8} {acc : List HeaderPair}
    (hb : isBlank b = true) : parseHeaderLinesAux (b :: tail) acc = none := by
  have h10 : b ≠ 10 := by intro heq; subst heq; simp [isBlank] at hb
  have h13 : b ≠ 13 := by intro heq; subst heq; simp [isBlank] at hb
  have hb10 : (b == 10) = false := beq_false_of_ne h10
  have hb13 : (b == 13) = false := beq_false_of_ne h13
  unfold parseHeaderLinesAux
  simp [hb10, hb13, hb]

-- --- validSingletonHeaders & decideKeepAlive ---

theorem validSingletonHeaders_iff (ver : HttpVersion) (hs : List HeaderPair) :
    validSingletonHeaders ver hs = true ↔ ValidSingletonSpec ver hs := by
  unfold validSingletonHeaders ValidSingletonSpec
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨hcl, hte⟩, hhost, h11⟩
    refine ⟨hcl, hte, hhost, ?_⟩
    intro hv11
    subst hv11
    rcases h11 with h1 | h10
    · exact h1
    · contradiction
  · rintro ⟨hcl, hte, hhost, h11⟩
    refine ⟨⟨hcl, hte⟩, hhost, ?_⟩
    cases ver with
    | http10 => exact Or.inr rfl
    | http11 => exact Or.inl (h11 rfl)

theorem validSingletonHeaders_http11_needs_host {hs : List HeaderPair}
    (h0 : countHeader hs hostHeaderName = 0) : validSingletonHeaders .http11 hs = false := by
  cases h : validSingletonHeaders .http11 hs with
  | false => rfl
  | true =>
    have hs' := (validSingletonHeaders_iff .http11 hs).mp h
    have := hs'.2.2.2 rfl
    omega

theorem validSingletonHeaders_http10_no_host {hs : List HeaderPair}
    (hcl : countHeader hs clHeaderName ≤ 1)
    (hte : countHeader hs teHeaderName ≤ 1)
    (hhost : countHeader hs hostHeaderName = 0) :
    validSingletonHeaders .http10 hs = true := by
  rw [validSingletonHeaders_iff]
  refine ⟨hcl, hte, by omega, fun h => by contradiction⟩

theorem decideKeepAlive_no_conn (ver : HttpVersion) (hs : List HeaderPair)
    (hconn : countHeader hs connHeaderName = 0) :
    decideKeepAlive ver hs = (ver == .http11) := by
  unfold countHeader at hconn
  have hnil : hs.filter (fun p => eqIgnoreCase p.name connHeaderName) = [] :=
    List.length_eq_zero_iff.mp hconn
  unfold decideKeepAlive
  rw [hnil]
  simp

theorem decideKeepAlive_close_wins (ver : HttpVersion) (hs : List HeaderPair)
    (hclose : ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value closeBytes = true) :
    decideKeepAlive ver hs = false := by
  unfold decideKeepAlive
  have hAny : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
      (fun c => listCarriesToken c closeBytes) = true := by
    rw [List.any_eq_true]
    rcases hclose with ⟨p, hp, hname, htok⟩
    exact ⟨p.value, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hname⟩, rfl⟩, htok⟩
  simp [hAny]

theorem decideKeepAlive_keep_alive (ver : HttpVersion) (hs : List HeaderPair)
    (hnoclose : ∀ p ∈ hs, eqIgnoreCase p.name connHeaderName = true → listCarriesToken p.value closeBytes = false)
    (hka : ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value keepAliveBytes = true) :
    decideKeepAlive ver hs = true := by
  unfold decideKeepAlive
  have hNoClose : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
      (fun c => listCarriesToken c closeBytes) = false := by
    cases h : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
        (fun c => listCarriesToken c closeBytes) with
    | false => rfl
    | true =>
      exfalso
      rw [List.any_eq_true] at h
      rcases h with ⟨c, hc, htok⟩
      rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
      rcases List.mem_filter.mp hp with ⟨hpm, hname⟩
      have hf := hnoclose p hpm hname
      rw [hf] at htok
      cases htok
  have hKa : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
      (fun c => listCarriesToken c keepAliveBytes) = true := by
    rw [List.any_eq_true]
    rcases hka with ⟨p, hp, hname, htok⟩
    exact ⟨p.value, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hname⟩, rfl⟩, htok⟩
  simp [hNoClose, hKa]

theorem decideKeepAlive_spec (ver : HttpVersion) (hs : List HeaderPair) :
    ReqKeepAliveSpec ver hs (decideKeepAlive ver hs) := by
  unfold ReqKeepAliveSpec decideKeepAlive
  by_cases hc : ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value closeBytes = true
  · simp [hc]
  · have hno : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
        (fun c => listCarriesToken c closeBytes) = false := by
      cases h : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
          (fun c => listCarriesToken c closeBytes) with
      | false => rfl
      | true =>
        exfalso
        rw [List.any_eq_true] at h
        rcases h with ⟨c, hmem, htok⟩
        rcases List.mem_map.mp hmem with ⟨p, hfp, rfl⟩
        rcases List.mem_filter.mp hfp with ⟨hp, hname⟩
        exact hc ⟨p, hp, hname, htok⟩
    simp only [hc, ↓reduceIte, hno, Bool.false_eq_true]
    by_cases hka : ∃ p ∈ hs, eqIgnoreCase p.name connHeaderName = true ∧ listCarriesToken p.value keepAliveBytes = true
    · simp only [hka, ↓reduceIte]
      have hya : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
          (fun c => listCarriesToken c keepAliveBytes) = true := by
        rw [List.any_eq_true]
        rcases hka with ⟨p, hp, hname, htok⟩
        exact ⟨p.value, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hname⟩, rfl⟩, htok⟩
      simp [hya]
    · have hnka : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
          (fun c => listCarriesToken c keepAliveBytes) = false := by
        cases h : ((hs.filter (fun p => eqIgnoreCase p.name connHeaderName)).map (fun p => p.value)).any
            (fun c => listCarriesToken c keepAliveBytes) with
        | false => rfl
        | true =>
          exfalso
          rw [List.any_eq_true] at h
          rcases h with ⟨c, hmem, htok⟩
          rcases List.mem_map.mp hmem with ⟨p, hfp, rfl⟩
          rcases List.mem_filter.mp hfp with ⟨hp, hname⟩
          exact hka ⟨p, hp, hname, htok⟩
      simp [hka, hnka]

-- --- parseHead ---

theorem parseHead_valid_request_line {sectionBytes : List UInt8} {h : ParsedHead}
    (hp : parseHead sectionBytes = some h) :
    let reqLineEnd := (findFirstByte 13 sectionBytes).getD sectionBytes.length
    ValidRequestLineSpec (sectionBytes.take reqLineEnd) h.reqLine := by
  unfold parseHead at hp
  split at hp
  · contradiction
  · cases hrl : parseRequestLine (sectionBytes.take ((findFirstByte 13 sectionBytes).getD sectionBytes.length)) with
    | none => simp [hrl] at hp
    | some rl =>
      simp [hrl] at hp
      cases hhs : parseHeaderLines sectionBytes ((findFirstByte 13 sectionBytes).getD sectionBytes.length + 1) with
      | none => simp [hhs] at hp
      | some hs =>
        simp [hhs] at hp
        rcases hp with ⟨_, rfl⟩
        exact parseRequestLine_sound hrl

theorem parseHead_valid_headers {sectionBytes : List UInt8} {h : ParsedHead}
    (hp : parseHead sectionBytes = some h) :
    ∀ p ∈ h.headers, ValidHeaderPairSpec p := by
  unfold parseHead at hp
  split at hp
  · contradiction
  · cases hrl : parseRequestLine (sectionBytes.take ((findFirstByte 13 sectionBytes).getD sectionBytes.length)) with
    | none => simp [hrl] at hp
    | some rl =>
      simp [hrl] at hp
      cases hhs : parseHeaderLines sectionBytes ((findFirstByte 13 sectionBytes).getD sectionBytes.length + 1) with
      | none => simp [hhs] at hp
      | some hs =>
        simp [hhs] at hp
        rcases hp with ⟨_, rfl⟩
        exact parseHeaderLines_valid_pairs hhs

theorem parseHead_keep_alive_spec {sectionBytes : List UInt8} {h : ParsedHead}
    (hp : parseHead sectionBytes = some h) :
    ReqKeepAliveSpec h.reqLine.version h.headers h.keepAlive := by
  unfold parseHead at hp
  split at hp
  · contradiction
  · cases hrl : parseRequestLine (sectionBytes.take ((findFirstByte 13 sectionBytes).getD sectionBytes.length)) with
    | none => simp [hrl] at hp
    | some rl =>
      simp [hrl] at hp
      cases hhs : parseHeaderLines sectionBytes ((findFirstByte 13 sectionBytes).getD sectionBytes.length + 1) with
      | none => simp [hhs] at hp
      | some hs =>
        simp [hhs] at hp
        rcases hp with ⟨_, rfl⟩
        exact decideKeepAlive_spec rl.version hs

theorem parseHead_no_stray_ctl {sectionBytes : List UInt8} {h : ParsedHead}
    (hp : parseHead sectionBytes = some h) : NoStrayControlSpec sectionBytes := by
  unfold parseHead at hp
  split at hp
  · contradiction
  · rename_i hok
    simp at hok
    exact noStrayControlByte_sound sectionBytes hok

theorem parseHead_singletons_and_ceilings {sectionBytes : List UInt8} {h : ParsedHead}
    (hp : parseHead sectionBytes = some h) :
    ValidSingletonSpec h.reqLine.version h.headers ∧
    h.headers.length ≤ requestMaximumHeaderCount ∧
    h.reqLine.target.pathPartCount ≤ requestMaximumPathPartCount := by
  unfold parseHead at hp
  split at hp
  · contradiction
  · cases hrl : parseRequestLine (sectionBytes.take ((findFirstByte 13 sectionBytes).getD sectionBytes.length)) with
    | none => simp [hrl] at hp
    | some rl =>
      simp [hrl] at hp
      cases hhs : parseHeaderLines sectionBytes ((findFirstByte 13 sectionBytes).getD sectionBytes.length + 1) with
      | none => simp [hhs] at hp
      | some hs =>
        simp [hhs] at hp
        by_cases hsing : validSingletonHeaders rl.version hs
        · simp [hsing] at hp
          subst hp
          refine ⟨(validSingletonHeaders_iff rl.version hs).mp hsing, parseHeaderLines_ceiling hhs, (parseRequestLine_sound hrl).2.1.2.2.2.1⟩
        · simp [hsing] at hp

theorem parseHead_rejects_empty : parseHead [] = none := by
  decide

-- --- parseContentLength ---

theorem parseContentLength_iff (bs : List UInt8) (n : Int) :
    parseContentLength bs = some n ↔
      bs ≠ [] ∧ (∀ b ∈ bs, isDigit b = true) ∧
      n = Int.ofNat (parseDecDigits bs 0) ∧ n ≤ int64Max := by
  unfold parseContentLength
  by_cases hempty : bs.isEmpty
  · have : bs = [] := List.isEmpty_iff.mp hempty
    subst this; simp
  · have hne : bs ≠ [] := fun h => hempty (by simp [h])
    by_cases hdig : bs.all isDigit
    · simp [hempty, hdig]
      by_cases hle : parseDecDigits bs 0 ≤ int64Max.toNat
      · simp [hle]
        have hint : int64Max = 2^63 - 1 := by decide
        constructor
        · intro heq; subst heq; refine ⟨hne, ?_, rfl, by omega⟩
          intro b hb; exact List.all_eq_true.mp hdig b hb
        · rintro ⟨_, _, rfl, _⟩; rfl
      · simp [hle]
        have hint : int64Max = 2^63 - 1 := by decide
        intro _ _ heq
        rw [heq]
        omega
    · have hall : ¬(∀ b ∈ bs, isDigit b = true) := by
        intro h; exact hdig (List.all_eq_true.mpr h)
      simp [hempty, hdig, hall]

theorem parseContentLength_range {bs : List UInt8} {n : Int}
    (h : parseContentLength bs = some n) : 0 ≤ n ∧ n ≤ int64Max := by
  rcases (parseContentLength_iff bs n).mp h with ⟨_, _, rfl, hmax⟩
  exact ⟨Int.natCast_nonneg _, hmax⟩

theorem parseContentLength_rejects_empty_and_signs (xs : List UInt8) :
    parseContentLength [] = none ∧
    parseContentLength (43 :: xs) = none ∧
    parseContentLength (45 :: xs) = none := by
  refine ⟨rfl, ?_, ?_⟩
  · have hd : isDigit 43 = false := by decide
    simp [parseContentLength, hd]
  · have hd : isDigit 45 = false := by decide
    simp [parseContentLength, hd]

-- --- parseChunkSize ---

theorem parseChunkSize_bounds {line : List UInt8} {n : Int}
    (h : parseChunkSize line = some n) :
    0 ≤ n ∧ n ≤ (2^60 + 15 : Int) ∧ n ≤ int64Max := by
  unfold parseChunkSize at h
  dsimp at h
  by_cases h0 : (findFirstByte 59 line).getD line.length == 0
  · simp [h0] at h
  · by_cases hxd : (line.take ((findFirstByte 59 line).getD line.length)).all isXdigit
    · by_cases hmax : parseHexDigits (line.take ((findFirstByte 59 line).getD line.length)) 0 > int64Max.toNat
      · simp [h0, hxd, hmax] at h
      · by_cases hsan : parseHexDigits (line.take ((findFirstByte 59 line).getD line.length)) 0 / 16 > theChunkSizeSanityBound.toNat
        · simp [h0, hxd, hmax, hsan] at h
        · by_cases hext : (line.drop ((findFirstByte 59 line).getD line.length)).any (fun b => b != 9 && isCntrl b)
          · simp [h0, hxd, hmax, hsan, hext] at h
          · simp [h0, hxd, hmax, hsan, hext] at h
            subst h
            have h2 : theChunkSizeSanityBound.toNat = 2^56 := by decide
            have h4 : int64Max = 2^63 - 1 := by decide
            refine ⟨Int.natCast_nonneg _, by omega, by omega⟩
    · simp [h0, hxd] at h

theorem parseChunkSize_overflow_free {line : List UInt8} {n : Int}
    (h : parseChunkSize line = some n) :
    ∀ total : Int, 0 ≤ total → total ≤ (2^62 : Int) → total + n ≤ int64Max := by
  intro total ht0 htle
  have hb := parseChunkSize_bounds h
  have h4 : int64Max = 2^63 - 1 := by decide
  omega

theorem parseChunkSize_rejects_empty_and_0x (xs : List UInt8) :
    parseChunkSize [] = none ∧
    parseChunkSize (59 :: xs) = none ∧
    parseChunkSize (48 :: 120 :: xs) = none := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [parseChunkSize, findFirstByte]
  · unfold parseChunkSize
    have hfind : findFirstByte 59 (48 :: 120 :: xs) = (findFirstByte 59 xs).map (· + 2) := by
      simp [findFirstByte]
      cases findFirstByte 59 xs <;> simp [Nat.add_assoc]
    have hidx : (findFirstByte 59 (48 :: 120 :: xs)).getD (48 :: 120 :: xs).length ≥ 2 := by
      rw [hfind]
      cases findFirstByte 59 xs <;> simp
    have hne0 : (((findFirstByte 59 (48 :: 120 :: xs)).getD (48 :: 120 :: xs).length) == 0) = false := by
      exact beq_false_of_ne (by omega)
    have htake : ∃ t, (48 :: 120 :: xs).take ((findFirstByte 59 (48 :: 120 :: xs)).getD (48 :: 120 :: xs).length) = 48 :: 120 :: t := by
      cases hk : (findFirstByte 59 (48 :: 120 :: xs)).getD (48 :: 120 :: xs).length with
      | zero => omega
      | succ k1 =>
        cases k1 with
        | zero => omega
        | succ k2 => exact ⟨xs.take k2, by simp⟩
    rcases htake with ⟨t, ht⟩
    have hx : isXdigit 120 = false := by decide
    have hall : ((48 :: 120 :: xs).take ((findFirstByte 59 (48 :: 120 :: xs)).getD (48 :: 120 :: xs).length)).all isXdigit = false := by
      rw [ht]; simp [hx]
    dsimp
    simp only [List.length_cons] at hne0 hall ⊢
    rw [hne0, hall]
    rfl

theorem parseChunkSize_rejects_ext_cntrl (a c : List UInt8) {b : UInt8}
    (hb9 : b ≠ 9) (hcnt : isCntrl b = true) :
    parseChunkSize (53 :: 59 :: (a ++ b :: c)) = none := by
  unfold parseChunkSize
  have hf59 : findFirstByte 59 (53 :: 59 :: (a ++ b :: c)) = some 1 := by
    simp [findFirstByte]
  have h120 : isXdigit 53 = true := by decide
  have hval : parseHexDigits [53] 0 = 5 := by decide
  have hm1 : ¬(5 > int64Max.toNat) := by decide
  have hm2 : ¬(5 / 16 > theChunkSizeSanityBound.toNat) := by decide
  have hany : ((59 :: (a ++ b :: c)).any (fun x => x != 9 && isCntrl x)) = true := by
    rw [List.any_eq_true]
    refine ⟨b, by simp, ?_⟩
    simp [hb9, hcnt]
  dsimp
  rw [hf59]
  simp [h120, hval, hm1, hm2, hany]

-- --- takeLine ---

theorem takeLine_spec {rest line after : List UInt8}
    (h : takeLine rest = some (line, after)) :
    rest = line ++ [13, 10] ++ after ∧
    line.length ≤ requestMaximumLineByteCount ∧
    (13 : UInt8) ∉ line := by
  unfold takeLine at h
  cases hf : findFirstByte 13 rest with
  | none => simp [hf] at h
  | some lineEnd =>
    simp [hf] at h
    rcases h with ⟨hle, hlen, h10, rfl, rfl⟩
    rcases findFirstByte_some_spec hf with ⟨_, h13, hprev⟩
    refine ⟨?_, ?_, ?_⟩
    · have hfull1 := take_cons_drop_of_getElem rest lineEnd (by omega)
      rw [h13] at hfull1
      have h10_val : rest[lineEnd + 1]'(by omega) = 10 := by
        rw [List.getElem?_eq_getElem (by omega)] at h10
        simpa using h10
      have hfull2 := take_cons_drop_of_getElem (rest.drop (lineEnd + 1)) 0 (by rw [List.length_drop]; omega)
      have h0_eq : (rest.drop (lineEnd + 1))[0]'(by rw [List.length_drop]; omega) = 10 := by
        simpa [List.getElem_drop] using h10_val
      rw [h0_eq, List.take_zero, List.drop_drop] at hfull2
      have hfull2' : rest.drop (lineEnd + 1) = 10 :: rest.drop (lineEnd + 2) := by simpa using hfull2
      rw [hfull2'] at hfull1
      simpa [List.append_assoc] using hfull1
    · rw [List.length_take]; omega
    · intro hmem
      rcases List.getElem_of_mem hmem with ⟨k, hk, hk13⟩
      have hklt : k < lineEnd := by rw [List.length_take] at hk; omega
      have hrk : rest[k]'(by omega) = 13 := by simpa [List.getElem_take] using hk13
      exact absurd hrk (hprev k hklt)

theorem takeLine_progress {rest line after : List UInt8}
    (h : takeLine rest = some (line, after)) : after.length + 2 ≤ rest.length :=
  takeLine_drop_lt h

theorem takeLine_rejects_bare_cr (line : List UInt8) (hline : (13 : UInt8) ∉ line) :
    takeLine (line ++ [13]) = none ∧
    ∀ x xs, x ≠ 10 → takeLine (line ++ 13 :: x :: xs) = none := by
  have hline' : ∀ y ∈ line, y ≠ 13 := fun y hy heq => hline (heq ▸ hy)
  constructor
  · unfold takeLine
    rw [findFirstByte_append_left line [13] hline']
    simp [findFirstByte]
  · intro x xs hx10
    unfold takeLine
    rw [findFirstByte_append_left line (13 :: x :: xs) hline']
    simp [findFirstByte]
    intro _
    exact hx10

-- --- readContentLengthBody ---

theorem readContentLengthBody_exact {tail : List UInt8} {maxBody : Nat} {clVal body rem : List UInt8}
    (h : readContentLengthBody tail maxBody clVal = .ok body rem) :
    ∃ n : Nat, parseContentLength clVal = some (Int.ofNat n) ∧
      n ≤ maxBody ∧ body.length = n ∧ tail = body ++ rem ∧ rem.length ≤ tail.length := by
  unfold readContentLengthBody at h
  cases hcl : parseContentLength clVal with
  | none => simp [hcl] at h
  | some cl =>
    simp [hcl] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · simp at h
        rcases h with ⟨rfl, rfl⟩
        have hnn : 0 ≤ cl := (parseContentLength_range hcl).1
        have hnat : Int.ofNat cl.toNat = cl := Int.toNat_of_nonneg hnn
        refine ⟨cl.toNat, congrArg some hnat.symm, by omega, by rw [List.length_take]; omega,
          (List.take_append_drop cl.toNat tail).symm, by rw [List.length_drop]; omega⟩

theorem readContentLengthBody_too_large {tail : List UInt8} {maxBody : Nat} {clVal : List UInt8}
    {cl : Int} (hcl : parseContentLength clVal = some cl) (hgt : cl.toNat > maxBody) :
    readContentLengthBody tail maxBody clVal = .tooLarge := by
  simp [readContentLengthBody, hcl, hgt]

theorem readContentLengthBody_truncated {tail : List UInt8} {maxBody : Nat} {clVal : List UInt8}
    {cl : Int} (hcl : parseContentLength clVal = some cl) (hle : cl.toNat ≤ maxBody)
    (htrunc : tail.length < cl.toNat) :
    readContentLengthBody tail maxBody clVal = .malformed := by
  have hngt : ¬(cl.toNat > maxBody) := by omega
  simp [readContentLengthBody, hcl, hngt, htrunc]

-- --- readTrailers, readChunks, readChunkedBody ---

theorem readTrailers_bounds (rest body : List UInt8) (cnt bytesTot : Nat) {outBody rem : List UInt8}
    (h : readTrailers rest body cnt bytesTot = .ok outBody rem) :
    outBody = body ∧ rem.length + 2 ≤ rest.length ∧ ∃ pref, rest = pref ++ rem := by
  unfold readTrailers at h
  split at h
  · contradiction
  · rename_i line afterLine htl
    have hspec := takeLine_spec htl
    have hprog := takeLine_drop_lt htl
    by_cases hemp : line.isEmpty
    · simp [hemp] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, hprog, ⟨line ++ [13, 10], by simpa [List.append_assoc] using hspec.1⟩⟩
    · by_cases hctl : !noStrayControlByte line
      · simp [hemp, hctl] at h
      · by_cases hbytes : bytesTot + line.length > requestMaximumTrailerSectionByteCount
        · simp [hemp, hctl, hbytes] at h
        · by_cases hcnt : cnt + 1 > requestMaximumTrailerCount
          · simp [hemp, hctl, hbytes, hcnt] at h
          · simp [hemp, hctl, hbytes, hcnt] at h
            have ih := readTrailers_bounds afterLine body (cnt + 1) (bytesTot + line.length) h
            rcases ih with ⟨rfl, hlen, ⟨pref2, hrec⟩⟩
            refine ⟨rfl, by omega, ⟨line ++ [13, 10] ++ pref2, ?_⟩⟩
            rw [hrec] at hspec
            simpa [List.append_assoc] using hspec.1
termination_by rest.length
decreasing_by
  have := takeLine_drop_lt ‹takeLine rest = some _›
  omega

theorem readTrailers_rejects_bad_trailer (rest body : List UInt8) (cnt bytesTot : Nat)
    {line afterLine : List UInt8}
    (htl : takeLine rest = some (line, afterLine))
    (hne : line.isEmpty = false) (hctl : noStrayControlByte line = false) :
    readTrailers rest body cnt bytesTot = .malformed := by
  unfold readTrailers
  split
  · next hnone => rw [htl] at hnone
  · next line' afterLine' hsome =>
    rw [htl] at hsome
    injection hsome with hpair
    cases hpair
    have hne' : ¬line.isEmpty = true := by simp [hne]
    simp [hne', hctl]

theorem readChunks_bounds (rest : List UInt8) (maxBody : Nat) (accBody : List UInt8) (totalBody : Nat)
    {outBody rem : List UInt8}
    (hacc : accBody.length = totalBody) (htot : totalBody ≤ maxBody)
    (h : readChunks rest maxBody accBody totalBody = .ok outBody rem) :
    outBody.length ≤ maxBody ∧ rem.length + 2 ≤ rest.length ∧ ∃ pref, rest = pref ++ rem := by
  unfold readChunks at h
  split at h
  · contradiction
  · rename_i line afterLine htl
    have hspec := takeLine_spec htl
    have hprog := takeLine_drop_lt htl
    cases hcs : parseChunkSize line with
    | none => simp [hcs] at h
    | some chunkSz =>
      simp [hcs] at h
      by_cases h0 : chunkSz = 0
      · simp [h0] at h
        have htr := readTrailers_bounds afterLine accBody 0 0 h
        rcases htr with ⟨rfl, hlen, ⟨pref2, hrec⟩⟩
        refine ⟨by omega, by omega, ⟨line ++ [13, 10] ++ pref2, ?_⟩⟩
        rw [hrec] at hspec
        simpa [List.append_assoc] using hspec.1
      · have h0b : (chunkSz == 0) = false := beq_false_of_ne h0
        simp [h0] at h
        by_cases hbig : totalBody + chunkSz.toNat > maxBody
        · simp [hbig] at h
        · by_cases hshort : afterLine.length < chunkSz.toNat + 2
          · simp [hbig, hshort] at h
          · simp [hbig, hshort] at h
            split at h
            · rename_i nextRest heq_nr
              have hacc2 : (accBody ++ afterLine.take chunkSz.toNat).length = totalBody + chunkSz.toNat := by
                rw [List.length_append, List.length_take]
                omega
              have htot2 : totalBody + chunkSz.toNat ≤ maxBody := by omega
              have hld : (afterLine.drop chunkSz.toNat).length = 2 + nextRest.length := by
                rw [heq_nr]; simp; omega
              rw [List.length_drop] at hld
              have hnext_lt : nextRest.length < rest.length := by omega
              have ih := readChunks_bounds nextRest maxBody (accBody ++ afterLine.take chunkSz.toNat) (totalBody + chunkSz.toNat) hacc2 htot2 h
              rcases ih with ⟨hb, hrem, ⟨pref2, hrec⟩⟩
              refine ⟨hb, by omega, ?_⟩
              have hafter : afterLine = afterLine.take chunkSz.toNat ++ [13, 10] ++ pref2 ++ rem := by
                conv => lhs; rw [← List.take_append_drop chunkSz.toNat afterLine, heq_nr, hrec]
                simp [List.append_assoc]
              have hdata_len : (afterLine.take chunkSz.toNat).length = chunkSz.toNat := by
                rw [List.length_take]; omega
              have htake_back : (afterLine.take chunkSz.toNat ++ 13 :: 10 :: (pref2 ++ rem)).take chunkSz.toNat = afterLine.take chunkSz.toNat := by
                exact List.take_left' hdata_len
              refine ⟨line ++ [13, 10] ++ afterLine.take chunkSz.toNat ++ [13, 10] ++ pref2, ?_⟩
              rw [hafter] at hspec
              simpa [List.append_assoc, htake_back] using hspec.1
            · contradiction
termination_by rest.length
decreasing_by
  omega

theorem readChunkedBody_bounds {tail : List UInt8} {maxBody : Nat} {body rem : List UInt8}
    (h : readChunkedBody tail maxBody = .ok body rem) :
    body.length ≤ maxBody ∧ rem.length + 2 ≤ tail.length ∧ ∃ pref, tail = pref ++ rem :=
  readChunks_bounds tail maxBody [] 0 rfl (Nat.zero_le _) h

theorem readChunkedBody_rejects_bad_terminator {tail : List UInt8} {maxBody : Nat}
    {line afterLine : List UInt8} {chunkSz : Int}
    (htl : takeLine tail = some (line, afterLine))
    (hcs : parseChunkSize line = some chunkSz)
    (hne0 : chunkSz ≠ 0)
    (hle : chunkSz.toNat ≤ maxBody)
    (hlen : afterLine.length ≥ chunkSz.toNat + 2)
    (hbad : ∀ nextRest, afterLine.drop chunkSz.toNat ≠ 13 :: 10 :: nextRest) :
    readChunkedBody tail maxBody = .malformed := by
  unfold readChunkedBody readChunks
  split
  · next hnone => rw [htl] at hnone
  · next line' afterLine' hsome =>
    rw [htl] at hsome
    injection hsome with hpair
    cases hpair
    have hbe0 : (chunkSz == 0) = false := beq_false_of_ne hne0
    have hnn : 0 ≤ chunkSz := (parseChunkSize_bounds hcs).1
    simp only [hcs, hbe0, Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · split
      · omega
      · try (split; · next nextRest heq => exact absurd heq (hbad nextRest); · rfl)
        rfl

-- --- readMessageBody ---

theorem readMessageBody_no_both_cl_te {tail : List UInt8} {maxBody : Nat} {h : ParsedHead}
    (hte : countHeader h.headers teHeaderName > 0)
    (hcl : countHeader h.headers clHeaderName > 0) :
    readMessageBody tail maxBody h = .malformed := by
  simp [readMessageBody, hte, hcl]

theorem readMessageBody_rejects_te_http10 {tail : List UInt8} {maxBody : Nat} {h : ParsedHead}
    (hte : countHeader h.headers teHeaderName > 0)
    (h10 : h.reqLine.version = .http10) :
    readMessageBody tail maxBody h = .malformed := by
  have hne : (HttpVersion.http10 != HttpVersion.http11) = true := rfl
  simp [readMessageBody, hte, h10, hne]

theorem readMessageBody_te_only_chunked_http11 {tail : List UInt8} {maxBody : Nat} {h : ParsedHead}
    {body rem : List UInt8}
    (hte : countHeader h.headers teHeaderName > 0)
    (hok : readMessageBody tail maxBody h = .ok body rem) :
    countHeader h.headers clHeaderName = 0 ∧
    h.reqLine.version = HttpVersion.http11 ∧
    eqIgnoreCase (getHeader h.headers teHeaderName) chunkedBytes = true := by
  unfold readMessageBody at hok
  simp [hte] at hok
  by_cases hcl : countHeader h.headers clHeaderName > 0
  · simp [hcl] at hok
  · cases hv : h.reqLine.version
    · have hne : (HttpVersion.http10 != HttpVersion.http11) = true := rfl
      simp [hcl, hv, hne] at hok
    · have hne : (HttpVersion.http11 != HttpVersion.http11) = false := rfl
      by_cases hchk : eqIgnoreCase (getHeader h.headers teHeaderName) chunkedBytes
      · exact ⟨by omega, rfl, hchk⟩
      · simp [hcl, hv, hne, hchk] at hok

theorem readMessageBody_bounds {tail : List UInt8} {maxBody : Nat} {h : ParsedHead}
    {body rem : List UInt8}
    (hok : readMessageBody tail maxBody h = .ok body rem) :
    body.length ≤ maxBody ∧ rem.length ≤ tail.length ∧ ∃ pref, tail = pref ++ rem := by
  unfold readMessageBody at hok
  dsimp at hok
  by_cases hte : countHeader h.headers teHeaderName > 0
  · simp [hte] at hok
    split at hok
    · contradiction
    · split at hok
      · contradiction
      · have hc := readChunkedBody_bounds hok
        exact ⟨hc.1, by omega, hc.2.2⟩
  · by_cases hcl : countHeader h.headers clHeaderName > 0
    · simp [hte, hcl] at hok
      have hc := readContentLengthBody_exact hok
      rcases hc with ⟨n, _, hn, hlen, htail, hrem⟩
      exact ⟨by omega, hrem, ⟨body, htail⟩⟩
    · simp [hte, hcl] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨Nat.zero_le _, Nat.le_refl _, ⟨[], rfl⟩⟩

-- --- readRequest (Master Smuggling, Refusal, and Prefix-Isolation Theorems) ---

theorem readRequest_smuggling_safe {bytes : List UInt8} {maxBody : Nat} {req : ParsedRequest}
    (hok : readRequest bytes maxBody = .ok req) :
    SmugglingSafeSpec bytes maxBody req := by
  unfold readRequest at hok
  cases hrs : readHeaderSection bytes with
  | error r => simp [hrs] at hok
  | ok sectionEnd =>
    simp [hrs] at hok
    cases hph : parseHead (bytes.take sectionEnd) with
    | none => simp [hph] at hok
    | some head =>
      simp [hph] at hok
      cases hmb : readMessageBody (bytes.drop (sectionEnd + 4)) maxBody head with
      | malformed => simp [hmb] at hok
      | tooLarge => simp [hmb] at hok
      | ok body remaining =>
        simp [hmb] at hok
        subst hok
        rcases readHeaderSection_bounds hrs with ⟨hsec_le, hsec_bytes⟩
        have hhead_ctl := parseHead_no_stray_ctl hph
        have hhead_sc := parseHead_singletons_and_ceilings hph
        have hhead_rl := parseHead_valid_request_line hph
        have hhead_hs := parseHead_valid_headers hph
        have hhead_ka := parseHead_keep_alive_spec hph
        have hmb_b := readMessageBody_bounds hmb
        have hrem_le : remaining.length ≤ (bytes.drop (sectionEnd + 4)).length := hmb_b.2.1
        have hdrop_len : (bytes.drop (sectionEnd + 4)).length = bytes.length - (sectionEnd + 4) := List.length_drop
        have hcons_ge : sectionEnd + 4 ≤ bytes.length - remaining.length := by omega
        have hcons_le : bytes.length - remaining.length ≤ bytes.length := by omega
        have hdrop_cons : bytes.drop (bytes.length - remaining.length) = remaining := by
          rcases hmb_b.2.2 with ⟨pref, htail⟩
          have hl : (bytes.drop (sectionEnd + 4)).length = pref.length + remaining.length := by
            rw [htail, List.length_append]
          have hcons_eq : bytes.length - remaining.length = sectionEnd + 4 + pref.length := by omega
          rw [hcons_eq, ← List.drop_drop (i := pref.length) (j := sectionEnd + 4)]
          rw [htail]
          exact List.drop_left' rfl
        have hframing : ReqBodyFramingSpec bytes maxBody
            { method := head.reqLine.method
            , targetPath := head.reqLine.target.targetPath
            , queryString := head.reqLine.target.queryString
            , hasQuery := head.reqLine.target.hasQuery
            , version := head.reqLine.version
            , pathPartCount := head.reqLine.target.pathPartCount
            , headers := head.headers
            , keepAlive := head.keepAlive
            , body := body
            , headEnd := sectionEnd
            , consumed := bytes.length - remaining.length } := by
          dsimp [ReqBodyFramingSpec]
          unfold readMessageBody at hmb
          dsimp at hmb
          by_cases hte : countHeader head.headers teHeaderName > 0
          · simp [hte] at hmb ⊢
            by_cases hcl : countHeader head.headers clHeaderName > 0
            · simp [hcl] at hmb
            · cases hv : head.reqLine.version with
              | http10 =>
                have hne : (HttpVersion.http10 != HttpVersion.http11) = true := rfl
                simp [hcl, hv, hne] at hmb
              | http11 =>
                have hne : (HttpVersion.http11 != HttpVersion.http11) = false := rfl
                by_cases hchk : eqIgnoreCase (getHeader head.headers teHeaderName) chunkedBytes
                · simp [hcl, hv, hne, hchk] at hmb
                  rw [hdrop_cons]
                  exact ⟨rfl, hchk, hmb⟩
                · simp [hcl, hv, hne, hchk] at hmb
          · simp [hte] at hmb ⊢
            by_cases hcl : countHeader head.headers clHeaderName > 0
            · simp [hcl] at hmb ⊢
              rcases readContentLengthBody_exact hmb with ⟨cl, hcl_eq, hcl_max, hbody_len, htail_take, _⟩
              have htail_len : (bytes.drop (sectionEnd + 4)).length = body.length + remaining.length := by
                rw [htail_take, List.length_append]
              have hcons_exact : bytes.length - remaining.length = sectionEnd + 4 + cl := by omega
              refine ⟨cl, hcl_eq, hcl_max, hbody_len, ?_, hcons_exact⟩
              rw [htail_take, ← hbody_len]
              exact (List.take_left' rfl).symm
            · simp [hcl] at hmb ⊢
              rcases hmb with ⟨rfl, hrem⟩
              subst hrem
              exact ⟨rfl, by omega⟩
        have hhead_rl' : ValidRequestLineSpec
            ((bytes.take sectionEnd).take ((findFirstByte 13 (bytes.take sectionEnd)).getD sectionEnd))
            head.reqLine := by
          simpa [List.length_take_of_le (by omega : sectionEnd ≤ bytes.length)] using hhead_rl
        refine ⟨hhead_sc.1.1, hhead_sc.1.2.1, ?_, ?_, hhead_sc.1.2.2.1, hhead_sc.1.2.2.2,
          hhead_ctl, ⟨head.reqLine, hhead_rl', rfl, rfl, rfl, rfl, rfl, rfl⟩,
          hhead_hs, hhead_ka, hsec_le, hhead_sc.2.1, hhead_sc.2.2, hmb_b.1, hframing, hcons_ge, hcons_le⟩
        · rintro ⟨hcl, hte⟩
          have := readMessageBody_no_both_cl_te hte hcl (tail := bytes.drop (sectionEnd + 4)) (maxBody := maxBody)
          rw [hmb] at this; contradiction
        · intro hte
          have hte_ok := readMessageBody_te_only_chunked_http11 hte hmb
          exact ⟨hte_ok.2.1, hte_ok.2.2⟩

theorem readHeaderSectionLoop_ne_bodyTooLarge (bytes : List UInt8) (scanStart served : Nat) :
    readHeaderSectionLoop bytes scanStart served ≠ .error .bodyTooLarge := by
  unfold readHeaderSectionLoop
  dsimp
  split
  · split
    · simp
    · split <;> simp
  · split
    · simp
    · split
      · exact readHeaderSectionLoop_ne_bodyTooLarge bytes _ _
      · simp
termination_by bytes.length - served
decreasing_by
  simp [requestReadScratchByteCount]
  omega

theorem readHeaderSection_ne_bodyTooLarge (bytes : List UInt8) :
    readHeaderSection bytes ≠ .error .bodyTooLarge := by
  unfold readHeaderSection
  split
  · simp
  · exact readHeaderSectionLoop_ne_bodyTooLarge bytes 0 (min bytes.length requestReadScratchByteCount)

theorem readRequest_refusal_accurate {bytes : List UInt8} {maxBody : Nat} {r : RequestRefusalKind}
    (herr : readRequest bytes maxBody = .error r) :
    (r = .requestLineTooLong → readHeaderSection bytes = .error .requestLineTooLong) ∧
    (r = .headerSectionTooLarge → readHeaderSection bytes = .error .headerSectionTooLarge) ∧
    (r = .bodyTooLarge →
      ∃ sectionEnd head,
        readHeaderSection bytes = .ok sectionEnd ∧
        parseHead (bytes.take sectionEnd) = some head ∧
        readMessageBody (bytes.drop (sectionEnd + 4)) maxBody head = .tooLarge) ∧
    (r = .none →
      readHeaderSection bytes = .error .none ∨
      ∃ sectionEnd,
        readHeaderSection bytes = .ok sectionEnd ∧
        (parseHead (bytes.take sectionEnd) = none ∨
          ∃ head, parseHead (bytes.take sectionEnd) = some head ∧
            readMessageBody (bytes.drop (sectionEnd + 4)) maxBody head = .malformed)) := by
  unfold readRequest at herr
  cases hrs : readHeaderSection bytes with
  | error r0 =>
    simp [hrs] at herr
    subst herr
    refine ⟨fun hr => by subst hr; rfl, fun hr => by subst hr; rfl, fun h => ?_, fun hr => ?_⟩
    · subst h
      exact absurd hrs (readHeaderSection_ne_bodyTooLarge bytes)
    · subst hr; exact Or.inl rfl
  | ok sectionEnd =>
    simp [hrs] at herr
    cases hph : parseHead (bytes.take sectionEnd) with
    | none =>
      simp [hph] at herr; subst herr
      exact ⟨fun h => by contradiction, fun h => by contradiction, fun h => by contradiction,
        fun _ => Or.inr ⟨sectionEnd, rfl, Or.inl hph⟩⟩
    | some head =>
      simp [hph] at herr
      cases hmb : readMessageBody (bytes.drop (sectionEnd + 4)) maxBody head with
      | malformed =>
        simp [hmb] at herr; subst herr
        exact ⟨fun h => by contradiction, fun h => by contradiction, fun h => by contradiction,
          fun _ => Or.inr ⟨sectionEnd, rfl, Or.inr ⟨head, hph, hmb⟩⟩⟩
      | tooLarge =>
        simp [hmb] at herr; subst herr
        exact ⟨fun h => by contradiction, fun h => by contradiction,
          fun _ => ⟨sectionEnd, head, rfl, hph, hmb⟩, fun h => by contradiction⟩
      | ok _ _ => simp [hmb] at herr

-- Prefix-isolation & framing uniqueness theorems
theorem findCRLFCRLF_take_prefix {bs : List UInt8} {i n : Nat}
    (h : findCRLFCRLF bs = some i) (hn : i + 4 ≤ n) :
    findCRLFCRLF (bs.take n) = some i := by
  induction bs generalizing i n with
  | nil => simp [findCRLFCRLF] at h
  | cons b rest ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp [findCRLFCRLF] at h ⊢
      split at h
      · next hs =>
        have hi : i = 0 := by simpa using h.symm
        subst hi
        have ht := (startsWithCRLFCRLF_iff _).mp hs
        have ht' : (b :: rest.take n').take 4 = [13, 10, 13, 10] := by
          have : (b :: rest.take n').take 4 = ((b :: rest).take (n' + 1)).take 4 := rfl
          rw [this, List.take_take, Nat.min_eq_left hn]
          exact ht
        simp [(startsWithCRLFCRLF_iff _).mpr ht']
      · next hns =>
        rcases Option.map_eq_some_iff.mp h with ⟨k, hk, hki⟩
        subst hki
        have hns' : startsWithCRLFCRLF (b :: rest.take n') = false := by
          cases hsw : startsWithCRLFCRLF (b :: rest.take n') with
          | false => rfl
          | true =>
            have ht' := (startsWithCRLFCRLF_iff _).mp hsw
            have hsub : (b :: rest).take 4 = (b :: rest.take n').take 4 := by
              change (b :: rest).take 4 = ((b :: rest).take (n' + 1)).take 4
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← hsub] at ht'
            exact absurd ((startsWithCRLFCRLF_iff _).mpr ht') hns
        have hkn : k + 4 ≤ n' := by omega
        simp [hns', ih hk hkn]

theorem findCRLFCRLF_none_take {bs : List UInt8} {n : Nat}
    (h : findCRLFCRLF bs = none) : findCRLFCRLF (bs.take n) = none := by
  cases hf : findCRLFCRLF (bs.take n) with
  | none => rfl
  | some k =>
    exfalso
    rcases findCRLFCRLF_some_spec hf with ⟨hklen, htake, _⟩
    have hk_le : k + 4 ≤ n := by rw [List.length_take] at hklen; omega
    have htake_bs : (bs.drop k).take 4 = [13, 10, 13, 10] := by
      rw [← take_drop_take_eq bs k 4 n hk_le]
      exact htake
    exact findCRLFCRLF_none_spec h k ((startsWithCRLFCRLF_iff _).mpr htake_bs)

theorem readHeaderSectionLoop_prefix (bytes : List UInt8) (scanStart served n endIdx : Nat)
    (hscan : scanStart ≤ min served bytes.length)
    (hstrad : scanStart = 0 ∨ scanStart + 3 ≤ min served bytes.length)
    (hno : ∀ j < scanStart, ¬startsWithCRLFCRLF ((bytes.take served).drop j))
    (hn : endIdx + 4 ≤ n) (hn_le : n ≤ bytes.length)
    (hok : readHeaderSectionLoop bytes scanStart served = .ok endIdx) :
    readHeaderSectionLoop (bytes.take n) scanStart (min served n) = .ok endIdx := by
  have hs := readHeaderSectionLoop_spec bytes scanStart served hscan hstrad hno hok
  unfold readHeaderSectionLoop at hok ⊢
  dsimp at hok ⊢
  have hpend : (bytes.take n).take (min served n) = (bytes.take served).take n := by
    rw [List.take_take, List.take_take]
    congr 1
    omega
  rw [hpend]
  cases hf : findCRLFCRLF ((bytes.take served).drop scanStart) with
  | some foundOffset =>
    simp [hf] at hok
    by_cases hreq : (findFirstByte 13 (bytes.take served)).getD (scanStart + foundOffset) > requestMaximumLineByteCount
    · simp [hreq] at hok
    · by_cases hsec : scanStart + foundOffset > requestMaximumHeaderSectionByteCount
      · simp [hreq, hsec] at hok
      · simp [hreq, hsec] at hok
        subst hok
        have hdrop_take : ((bytes.take served).take n).drop scanStart = ((bytes.take served).drop scanStart).take (n - scanStart) := by
          rw [List.drop_take]
        have hfo_le : foundOffset + 4 ≤ n - scanStart := by omega
        rw [hdrop_take, findCRLFCRLF_take_prefix hf hfo_le]
        simp only
        have hline_eq : (findFirstByte 13 ((bytes.take served).take n)).getD (scanStart + foundOffset) =
            (findFirstByte 13 (bytes.take served)).getD (scanStart + foundOffset) := by
          cases hf13 : findFirstByte 13 (bytes.take served) with
          | none =>
            have hnone_t : findFirstByte 13 ((bytes.take served).take n) = none := by
              cases hft : findFirstByte 13 ((bytes.take served).take n) with
              | none => rfl
              | some k =>
                exfalso
                rcases findFirstByte_some_spec hft with ⟨hklen, hk13, _⟩
                have hkl : k < (bytes.take served).length := by rw [List.length_take] at hklen; omega
                have h13' : (bytes.take served)[k]'hkl = 13 := by simpa [List.getElem_take] using hk13
                exact findFirstByte_none_spec hf13 13 (h13' ▸ List.getElem_mem hkl) rfl
            simp [hnone_t]
          | some r =>
            rcases findFirstByte_some_spec hf13 with ⟨hrlen, hr13, hrmin⟩
            have hlt_p : scanStart + foundOffset < (bytes.take served).length := by
              rcases findCRLFCRLF_some_spec hf with ⟨hlen, _, _⟩
              rw [List.length_drop] at hlen; omega
            have h13_end : (bytes.take served)[scanStart + foundOffset]'hlt_p = 13 := by
              rcases findCRLFCRLF_some_spec hf with ⟨_, htake, _⟩
              have h4 := congrArg (fun l => l[0]?) htake
              simp [List.getElem?_drop] at h4
              rw [List.getElem?_eq_getElem hlt_p] at h4
              simpa using h4
            have hr_le : r ≤ scanStart + foundOffset := by
              by_cases hgt : scanStart + foundOffset < r
              · exact absurd h13_end (hrmin (scanStart + foundOffset) hgt)
              · omega
            have hr_lt_n : r < n := by omega
            have hft : findFirstByte 13 ((bytes.take served).take n) = some r :=
              findFirstByte_take_prefix hf13 hr_lt_n
            rw [hft]
        rw [hline_eq]
        simp [hreq, hsec]
  | none =>
    simp [hf] at hok
    have hdrop_take : ((bytes.take served).take n).drop scanStart = ((bytes.take served).drop scanStart).take (n - scanStart) := by
      rw [List.drop_take]
    rw [hdrop_take, findCRLFCRLF_none_take hf]
    simp only
    by_cases hbig : min served bytes.length > requestMaximumHeaderSectionByteCount + 3
    · simp [hbig] at hok
    · by_cases hlt : served < bytes.length
      · simp [hbig, hlt] at hok
        have hserved_lt_n : served < n := by
          by_cases hle_ns : n ≤ served
          · exfalso
            have h_end_le_served : endIdx + 4 ≤ served := by omega
            have htake4 : ((bytes.take served).drop endIdx).take 4 = [13, 10, 13, 10] := by
              rw [take_drop_take_eq bytes endIdx 4 served h_end_le_served]
              exact hs.2.2.1
            have hstarts : startsWithCRLFCRLF ((bytes.take served).drop endIdx) = true :=
              (startsWithCRLFCRLF_iff _).mpr htake4
            by_cases hjs : endIdx < scanStart
            · exact hno endIdx hjs hstarts
            · have hdrop : ((bytes.take served).drop scanStart).drop (endIdx - scanStart) = (bytes.take served).drop endIdx := by
                rw [List.drop_drop]; congr 1; omega
              rw [← hdrop] at hstarts
              exact findCRLFCRLF_none_spec hf (endIdx - scanStart) hstarts
          · omega
        have htake_eq : (bytes.take served).take n = bytes.take served :=
          List.take_of_length_le (by rw [List.length_take]; omega)
        have hlt_n : min served n < min n bytes.length := by omega
        rw [htake_eq]
        simp [hbig, hlt_n]
        have hmin_eq : min n (min bytes.length (min served n + requestReadScratchByteCount)) =
            min (min bytes.length (served + requestReadScratchByteCount)) n := by
          omega
        rw [hmin_eq]
        let nextScan := if min served bytes.length > scanStart + 3 then min served bytes.length - 3 else scanStart
        let nextServed := min bytes.length (served + requestReadScratchByteCount)
        have hnext_scan : nextScan ≤ min nextServed bytes.length := by
          dsimp [nextScan, nextServed]
          split <;> omega
        have hnext_strad : nextScan = 0 ∨ nextScan + 3 ≤ min nextServed bytes.length := by
          dsimp [nextScan, nextServed]
          split
          · right; omega
          · rcases hstrad with rfl | hst
            · exact Or.inl rfl
            · exact Or.inr (by omega)
        have hno_next : ∀ j < nextScan, ¬startsWithCRLFCRLF ((bytes.take nextServed).drop j) := by
          intro j hj hstarts
          have h_none := findCRLFCRLF_none_spec hf
          have hplen : (bytes.take served).length = min served bytes.length := List.length_take
          have hj4 : j + 4 ≤ min served bytes.length := by
            by_cases hjscan : j < scanStart
            · rcases hstrad with rfl | hst
              · omega
              · omega
            · dsimp [nextScan] at hj; split at hj <;> omega
          have hstarts4 := (startsWithCRLFCRLF_iff _).mp hstarts
          have htake4 : ((bytes.take served).drop j).take 4 = [13, 10, 13, 10] := by
            have hmin2 : j + 4 ≤ nextServed := by
              have : min served bytes.length ≤ nextServed := by dsimp [nextServed]; omega
              omega
            rw [take_drop_take_eq bytes j 4 served (by omega)]
            rw [← take_drop_take_eq bytes j 4 nextServed hmin2]
            exact hstarts4
          have hp : startsWithCRLFCRLF ((bytes.take served).drop j) = true :=
            (startsWithCRLFCRLF_iff _).mpr htake4
          by_cases hjscan : j < scanStart
          · exact hno j hjscan hp
          · have hdrop : ((bytes.take served).drop scanStart).drop (j - scanStart) = (bytes.take served).drop j := by
              rw [List.drop_drop]; congr 1; omega
            rw [← hdrop] at hp
            exact h_none (j - scanStart) hp
        exact readHeaderSectionLoop_prefix bytes nextScan nextServed n endIdx hnext_scan hnext_strad hno_next hn hn_le hok
      · simp [hbig, hlt] at hok
termination_by bytes.length - served
decreasing_by
  simp [requestReadScratchByteCount]
  omega

theorem readHeaderSection_prefix {bytes : List UInt8} {n endIdx : Nat}
    (hok : readHeaderSection bytes = .ok endIdx) (hn : endIdx + 4 ≤ n) (hn_le : n ≤ bytes.length) :
    readHeaderSection (bytes.take n) = .ok endIdx := by
  unfold readHeaderSection at hok ⊢
  cases hbe : bytes.isEmpty with
  | true => simp [hbe] at hok
  | false =>
    simp [hbe] at hok
    have hne : (bytes.take n).isEmpty = false := by
      cases hn0 : n with
      | zero => omega
      | succ k =>
        cases bytes with
        | nil => simp at hbe
        | cons b bs => simp
    simp [hne]
    have hmin : min n (min bytes.length requestReadScratchByteCount) =
        min (min bytes.length requestReadScratchByteCount) n := by
      omega
    rw [hmin]
    exact readHeaderSectionLoop_prefix bytes 0 (min bytes.length requestReadScratchByteCount) n endIdx (by simp) (Or.inl rfl) (fun j hj => by omega) hn hn_le hok

theorem takeLine_exact (line p : List UInt8) (hline : (13 : UInt8) ∉ line) (hlen : line.length ≤ requestMaximumLineByteCount) :
    takeLine (line ++ [13, 10] ++ p) = some (line, p) := by
  unfold takeLine
  have hline' : ∀ x ∈ line, x ≠ 13 := fun x hx heq => hline (heq ▸ hx)
  have h13_app : findFirstByte 13 (line ++ [13, 10] ++ p) = some line.length := by
    rw [List.append_assoc, findFirstByte_append_left line ([13, 10] ++ p) hline']
    simp [findFirstByte]
  rw [h13_app]
  simp only
  have hnot_gt : ¬(line.length > requestMaximumLineByteCount) := by omega
  have hnot_lt : ¬((line ++ [13, 10] ++ p).length < line.length + 2) := by simp
  have h10 : (line ++ [13, 10] ++ p)[line.length + 1]? = some 10 := by
    rw [List.append_assoc, List.getElem?_append_right (by omega)]
    simp
  have htake : (line ++ [13, 10] ++ p).take line.length = line := by
    rw [List.append_assoc]
    exact List.take_left' rfl
  have hdrop : (line ++ [13, 10] ++ p).drop (line.length + 2) = p := by
    have hlen2 : (line ++ [13, 10]).length = line.length + 2 := by simp
    exact List.drop_left' hlen2
  simp [hnot_gt]

theorem readTrailers_prefix (pref rem body : List UInt8) (cnt bytesTot : Nat) {outBody : List UInt8}
    (h : readTrailers (pref ++ rem) body cnt bytesTot = .ok outBody rem) :
    readTrailers pref body cnt bytesTot = .ok outBody [] := by
  unfold readTrailers at h ⊢
  split at h
  · contradiction
  · rename_i line afterLine htl
    have hspec := takeLine_spec htl
    by_cases hemp : line.isEmpty
    · simp [hemp] at h
      rcases h with ⟨rfl, hrem⟩
      have heq : pref ++ rem = (line ++ [13, 10]) ++ rem := by
        simpa [List.append_assoc, hrem] using hspec.1
      have hpref : pref = line ++ [13, 10] := List.append_cancel_right heq
      rw [hpref]
      have htl' : takeLine (line ++ [13, 10]) = some (line, []) := by
        simpa using takeLine_exact line [] hspec.2.2 hspec.2.1
      split
      · next hnone => rw [htl'] at hnone; contradiction
      · next l' a' hsome =>
        rw [htl'] at hsome; injection hsome with hp; cases hp
        simp [hemp]
    · by_cases hctl : !noStrayControlByte line
      · simp [hemp, hctl] at h
      · by_cases hbytes : bytesTot + line.length > requestMaximumTrailerSectionByteCount
        · simp [hemp, hctl, hbytes] at h
        · by_cases hcnt : cnt + 1 > requestMaximumTrailerCount
          · simp [hemp, hctl, hbytes, hcnt] at h
          · simp [hemp, hctl, hbytes, hcnt] at h
            have htr := readTrailers_bounds afterLine body (cnt + 1) (bytesTot + line.length) h
            rcases htr.2.2 with ⟨pref2, rfl⟩
            have heq : pref ++ rem = (line ++ [13, 10] ++ pref2) ++ rem := by
              simpa [List.append_assoc] using hspec.1
            have hpref : pref = line ++ [13, 10] ++ pref2 := List.append_cancel_right heq
            rw [hpref]
            have htl' := takeLine_exact line pref2 hspec.2.2 hspec.2.1
            split
            · next hnone => rw [htl'] at hnone; contradiction
            · next l' a' hsome =>
              rw [htl'] at hsome; injection hsome with hp; cases hp
              simp [hemp, hctl, hbytes, hcnt]
              exact readTrailers_prefix pref2 rem body (cnt + 1) (bytesTot + line.length) h
termination_by pref.length
decreasing_by
  have h1 := congrArg List.length hpref
  simp at h1
  omega

theorem readChunks_prefix (pref rem : List UInt8) (maxBody : Nat) (accBody : List UInt8) (totalBody : Nat)
    {outBody : List UInt8}
    (hacc : accBody.length = totalBody) (_htot : totalBody ≤ maxBody)
    (h : readChunks (pref ++ rem) maxBody accBody totalBody = .ok outBody rem) :
    readChunks pref maxBody accBody totalBody = .ok outBody [] := by
  unfold readChunks at h ⊢
  split at h
  · contradiction
  · rename_i line afterLine htl
    have hspec := takeLine_spec htl
    cases hcs : parseChunkSize line with
    | none => simp [hcs] at h
    | some chunkSz =>
      simp [hcs] at h
      by_cases h0 : chunkSz = 0
      · simp [h0] at h
        have htr := readTrailers_bounds afterLine accBody 0 0 h
        rcases htr.2.2 with ⟨pref2, rfl⟩
        have heq : pref ++ rem = (line ++ [13, 10] ++ pref2) ++ rem := by
          simpa [List.append_assoc] using hspec.1
        have hpref : pref = line ++ [13, 10] ++ pref2 := List.append_cancel_right heq
        rw [hpref]
        have htl' := takeLine_exact line pref2 hspec.2.2 hspec.2.1
        split
        · next hnone => rw [htl'] at hnone; contradiction
        · next l' a' hsome =>
          rw [htl'] at hsome; injection hsome with hp; cases hp
          have h0t : (chunkSz == 0) = true := by simp [h0]
          simp [hcs, h0t]
          exact readTrailers_prefix pref2 rem accBody 0 0 h
      · have h0f : (chunkSz == 0) = false := beq_false_of_ne h0
        simp [h0] at h
        by_cases hnb : totalBody + chunkSz.toNat > maxBody
        · simp [hnb] at h
        · by_cases hns : afterLine.length < chunkSz.toNat + 2
          · simp [hnb, hns] at h
          · simp [hnb, hns] at h
            split at h
            · rename_i nextRest heq_nr
              have hacc2 : (accBody ++ afterLine.take chunkSz.toNat).length = totalBody + chunkSz.toNat := by
                rw [List.length_append, List.length_take]; omega
              have htot2 : totalBody + chunkSz.toNat ≤ maxBody := by omega
              have hcb := readChunks_bounds nextRest maxBody (accBody ++ afterLine.take chunkSz.toNat) (totalBody + chunkSz.toNat) hacc2 htot2 h
              rcases hcb.2.2 with ⟨pref2, rfl⟩
              have hpref_data : afterLine = (afterLine.take chunkSz.toNat ++ [13, 10] ++ pref2) ++ rem := by
                conv => lhs; rw [← List.take_append_drop chunkSz.toNat afterLine, heq_nr]
                simp [List.append_assoc]
              have hdata_len : (afterLine.take chunkSz.toNat).length = chunkSz.toNat := by
                rw [List.length_take]; omega
              have htake_back : (afterLine.take chunkSz.toNat ++ 13 :: 10 :: (pref2 ++ rem)).take chunkSz.toNat = afterLine.take chunkSz.toNat := by
                exact List.take_left' hdata_len
              have heq : pref ++ rem = (line ++ [13, 10] ++ afterLine.take chunkSz.toNat ++ [13, 10] ++ pref2) ++ rem := by
                rw [hpref_data] at hspec
                simpa [List.append_assoc, htake_back] using hspec.1
              have hpref : pref = line ++ [13, 10] ++ afterLine.take chunkSz.toNat ++ [13, 10] ++ pref2 :=
                List.append_cancel_right heq
              have htl' : takeLine pref = some (line, afterLine.take chunkSz.toNat ++ 13 :: 10 :: pref2) := by
                have hex := takeLine_exact line (afterLine.take chunkSz.toNat ++ 13 :: 10 :: pref2) hspec.2.2 hspec.2.1
                rw [hpref]
                simpa [List.append_assoc, List.cons_append] using hex
              have hdrop_data : (afterLine.take chunkSz.toNat ++ 13 :: 10 :: pref2).drop chunkSz.toNat = 13 :: 10 :: pref2 :=
                List.drop_left' hdata_len
              have htake_data : (afterLine.take chunkSz.toNat ++ 13 :: 10 :: pref2).take chunkSz.toNat = afterLine.take chunkSz.toNat :=
                List.take_left' hdata_len
              have hpref_lt : pref2.length < pref.length := by
                have hl := congrArg List.length hpref
                simp [hdata_len] at hl
                omega
              split
              · next hnone => rw [htl'] at hnone; contradiction
              · next l' a' hsome =>
                rw [htl'] at hsome; injection hsome with hp; cases hp
                simp [hcs, h0f, hnb, hdata_len]
                rw [hdrop_data]
                simp
                exact readChunks_prefix pref2 rem maxBody (accBody ++ afterLine.take chunkSz.toNat) (totalBody + chunkSz.toNat) hacc2 htot2 h
            · contradiction
termination_by pref.length
decreasing_by
  omega

theorem readMessageBody_prefix (pref rem : List UInt8) (maxBody : Nat) (h : ParsedHead) {body : List UInt8}
    (hok : readMessageBody (pref ++ rem) maxBody h = .ok body rem) :
    readMessageBody pref maxBody h = .ok body [] := by
  unfold readMessageBody at hok ⊢
  dsimp at hok ⊢
  by_cases hte : countHeader h.headers teHeaderName > 0
  · simp [hte] at hok ⊢
    by_cases hcl : countHeader h.headers clHeaderName > 0
    · simp [hcl] at hok
    · cases hv : h.reqLine.version
      · have hne : (HttpVersion.http10 != HttpVersion.http11) = true := rfl
        simp [hcl, hv, hne] at hok
      · have hne : (HttpVersion.http11 != HttpVersion.http11) = false := rfl
        simp [hcl, hv, hne] at hok ⊢
        by_cases hchk : eqIgnoreCase (getHeader h.headers teHeaderName) chunkedBytes
        · simp [hchk] at hok ⊢
          exact readChunks_prefix pref rem maxBody [] 0 rfl (Nat.zero_le _) hok
        · simp [hchk] at hok
  · by_cases hcl : countHeader h.headers clHeaderName > 0
    · simp [hte, hcl] at hok ⊢
      unfold readContentLengthBody at hok ⊢
      cases hpcl : parseContentLength (getHeader h.headers clHeaderName) with
      | none => simp [hpcl] at hok
      | some cl =>
        simp [hpcl] at hok ⊢
        split at hok
        · contradiction
        · rename_i hnb
          split at hok
          · contradiction
          · rename_i hns
            simp at hok
            rcases hok with ⟨rfl, hdrop⟩
            have hnn := (parseContentLength_range hpcl).1
            have hlen_app : (pref ++ rem).length = pref.length + rem.length := List.length_append
            have hle_app : cl.toNat ≤ (pref ++ rem).length := by omega
            have hlen : ((pref ++ rem).take cl.toNat).length = cl.toNat := by
              rw [List.length_take, Nat.min_eq_left hle_app]
            have heq : pref ++ rem = (pref ++ rem).take cl.toNat ++ rem := by
              conv => lhs; rw [← List.take_append_drop cl.toNat (pref ++ rem), hdrop]
            have hpref_eq : pref = (pref ++ rem).take cl.toNat := List.append_cancel_right heq
            have hpref_len : pref.length = cl.toNat := by rw [hpref_eq, hlen]
            simp [hnb]
            split
            · omega
            · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
              exact congrArg (fun x => BodyReadOutcome.ok x []) hpref_eq
    · simp [hte, hcl] at hok ⊢
      rcases hok with ⟨rfl, hrem⟩
      subst hrem
      exact ⟨rfl, rfl⟩

theorem drop_take_eq_of_drop {α : Type _} (bytes pref rem : List α) (k : Nat)
    (hk : k ≤ bytes.length) (hdrop : bytes.drop k = pref ++ rem) :
    (bytes.take (k + pref.length)).drop k = pref := by
  have hbytes : bytes = bytes.take k ++ (pref ++ rem) := by
    rw [← hdrop, List.take_append_drop]
  have hlen : (bytes.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [hbytes]
  rw [← List.append_assoc]
  have hlen2 : (bytes.take k ++ pref).length = k + pref.length := by simp [hlen]
  rw [← hlen2, List.take_left' rfl]
  simp [hlen]

theorem readRequest_prefix_isolation {bytes : List UInt8} {maxBody : Nat} {req : ParsedRequest}
    (hok : readRequest bytes maxBody = .ok req) :
    readRequest (bytes.take req.consumed) maxBody = .ok req := by
  unfold readRequest at hok ⊢
  cases hrs : readHeaderSection bytes with
  | error _ => simp [hrs] at hok
  | ok sectionEnd =>
    simp [hrs] at hok
    cases hph : parseHead (bytes.take sectionEnd) with
    | none => simp [hph] at hok
    | some head =>
      simp [hph] at hok
      cases hmb : readMessageBody (bytes.drop (sectionEnd + 4)) maxBody head with
      | malformed => simp [hmb] at hok
      | tooLarge => simp [hmb] at hok
      | ok body remaining =>
        simp [hmb] at hok
        subst hok
        have hsec_le := (readHeaderSection_bounds hrs).1
        have hsec_bytes := (readHeaderSection_bounds hrs).2
        have hmbb := readMessageBody_bounds hmb
        rcases hmbb.2.2 with ⟨pref, htail⟩
        have hrem_le : remaining.length ≤ bytes.length - (sectionEnd + 4) := by
          have := hmbb.2.1; rw [List.length_drop] at this; exact this
        have hcons_eq : bytes.length - remaining.length = sectionEnd + 4 + pref.length := by
          have hl := congrArg List.length htail
          rw [List.length_drop, List.length_append] at hl
          omega
        have hrs_pref : readHeaderSection (bytes.take (bytes.length - remaining.length)) = .ok sectionEnd :=
          readHeaderSection_prefix hrs (by omega) (by omega)
        have htake_head : (bytes.take (bytes.length - remaining.length)).take sectionEnd = bytes.take sectionEnd := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hdrop_tail : (bytes.take (bytes.length - remaining.length)).drop (sectionEnd + 4) = pref := by
          rw [hcons_eq]
          exact drop_take_eq_of_drop bytes pref remaining (sectionEnd + 4) hsec_bytes htail
        have hmb_pref := readMessageBody_prefix pref remaining maxBody head (htail ▸ hmb)
        simp [hrs_pref, htake_head, hph, hdrop_tail, hmb_pref]

-- --- Pipelining / Sequential Composition ---

theorem findCRLFCRLF_append_some {a b : List UInt8} {k : Nat}
    (h : findCRLFCRLF a = some k) :
    findCRLFCRLF (a ++ b) = some k := by
  induction a generalizing k with
  | nil => simp [findCRLFCRLF] at h
  | cons x xs _ =>
    rcases findCRLFCRLF_some_spec h with ⟨hklen, htake4, _⟩
    have h4 : k + 4 ≤ (x :: xs).length := hklen
    have heq : (x :: xs ++ b).take (x :: xs).length = x :: xs := List.take_left' rfl
    cases hf : findCRLFCRLF (x :: xs ++ b) with
    | none =>
      exfalso
      have hsw : startsWithCRLFCRLF ((x :: xs ++ b).drop k) = true := by
        rw [startsWithCRLFCRLF_iff]
        have hdk : (x :: xs ++ b).drop k = (x :: xs).drop k ++ b := List.drop_append_of_le_length (by omega)
        rw [hdk]
        have hl4 : 4 ≤ ((x :: xs).drop k).length := by rw [List.length_drop]; omega
        have := List.take_append_of_le_length (l₁ := (x :: xs).drop k) (l₂ := b) (i := 4) hl4
        simpa [this] using htake4
      exact findCRLFCRLF_none_spec hf k hsw
    | some j =>
      rcases findCRLFCRLF_some_spec hf with ⟨_, _, hjmin⟩
      have hle_j : j ≤ k := by
        by_cases hjk : j ≤ k
        · exact hjk
        · exfalso
          have hsw : startsWithCRLFCRLF ((x :: xs ++ b).drop k) = true := by
            rw [startsWithCRLFCRLF_iff]
            have hdk : (x :: xs ++ b).drop k = (x :: xs).drop k ++ b := List.drop_append_of_le_length (by omega)
            rw [hdk]
            have hl4 : 4 ≤ ((x :: xs).drop k).length := by rw [List.length_drop]; omega
            have := List.take_append_of_le_length (l₁ := (x :: xs).drop k) (l₂ := b) (i := 4) hl4
            simpa [this] using htake4
          exact hjmin k (by omega) hsw
      have hj4' : j + 4 ≤ (x :: xs).length := by omega
      have hsame := findCRLFCRLF_take_prefix hf hj4'
      rw [heq, h] at hsame
      injection hsame with hjk
      exact hjk ▸ rfl

theorem findFirstByte_append_some {t : UInt8} {a b : List UInt8} {k : Nat}
    (h : findFirstByte t a = some k) :
    findFirstByte t (a ++ b) = some k := by
  induction a generalizing k with
  | nil => simp [findFirstByte] at h
  | cons x xs ih =>
    simp only [List.cons_append, findFirstByte] at h ⊢
    by_cases hx : x == t
    · simp [hx] at h ⊢; exact h
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hk : findFirstByte t xs with
      | none => simp [hk] at h
      | some k' =>
        simp [hk] at h
        subst h
        simp [ih hk]

theorem readHeaderSectionLoop_append_ok
    (bytes1 bytes2 : List UInt8) (scanStart served1 served2 endIdx : Nat)
    (hscan : scanStart ≤ served1)
    (hserved1_le : served1 ≤ bytes1.length)
    (hserved_rel : (served1 < bytes1.length ∧ served2 = served1) ∨
      (served1 = bytes1.length ∧ bytes1.length ≤ served2 ∧ served2 ≤ bytes1.length + bytes2.length))
    (hok : readHeaderSectionLoop bytes1 scanStart served1 = .ok endIdx) :
    readHeaderSectionLoop (bytes1 ++ bytes2) scanStart served2 = .ok endIdx := by
  rcases hserved_rel with ⟨hlt1, heq_s⟩ | ⟨hs1, hle2, hle_tot⟩
  · rw [heq_s]
    unfold readHeaderSectionLoop at hok ⊢
    dsimp at hok ⊢
    have ht1 : bytes1.take served1 = (bytes1 ++ bytes2).take served1 := by
      rw [List.take_append_of_le_length (by omega)]
    rw [← ht1]
    cases hf : findCRLFCRLF ((bytes1.take served1).drop scanStart) with
    | some fo =>
      simp [hf] at hok ⊢
      exact hok
    | none =>
      simp [hf, Nat.min_eq_left hserved1_le] at hok ⊢
      by_cases hbig : served1 > requestMaximumHeaderSectionByteCount + 3
      · simp [hbig] at hok
      · have hlt2 : served1 < bytes1.length + bytes2.length := by omega
        simp [hbig, hlt1, hlt2] at hok ⊢
        let nextScan := if served1 > scanStart + 3 then served1 - 3 else scanStart
        have hns_le : nextScan ≤ min bytes1.length (served1 + requestReadScratchByteCount) := by
          dsimp [nextScan]; split <;> omega
        have hrel' :
            (min bytes1.length (served1 + requestReadScratchByteCount) < bytes1.length ∧
              min (bytes1.length + bytes2.length) (served1 + requestReadScratchByteCount) =
                min bytes1.length (served1 + requestReadScratchByteCount)) ∨
            (min bytes1.length (served1 + requestReadScratchByteCount) = bytes1.length ∧
              bytes1.length ≤ min (bytes1.length + bytes2.length) (served1 + requestReadScratchByteCount) ∧
              min (bytes1.length + bytes2.length) (served1 + requestReadScratchByteCount) ≤ bytes1.length + bytes2.length) := by
          by_cases hlt' : served1 + requestReadScratchByteCount < bytes1.length
          · left; omega
          · right; omega
        exact readHeaderSectionLoop_append_ok bytes1 bytes2 nextScan
          (min bytes1.length (served1 + requestReadScratchByteCount))
          (min (bytes1.length + bytes2.length) (served1 + requestReadScratchByteCount))
          endIdx hns_le (Nat.min_le_left _ _) hrel' hok
  · subst hs1
    unfold readHeaderSectionLoop at hok ⊢
    dsimp at hok ⊢
    have ht1 : bytes1.take bytes1.length = bytes1 := List.take_length
    rw [ht1] at hok
    have htake_eq : (bytes1 ++ bytes2).take served2 = bytes1 ++ bytes2.take (served2 - bytes1.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have hdrop_eq : ((bytes1 ++ bytes2).take served2).drop scanStart =
        bytes1.drop scanStart ++ bytes2.take (served2 - bytes1.length) := by
      rw [htake_eq, List.drop_append_of_le_length hscan]
    cases hf : findCRLFCRLF (bytes1.drop scanStart) with
    | some fo =>
      simp [hf] at hok
      have hf2 : findCRLFCRLF (((bytes1 ++ bytes2).take served2).drop scanStart) = some fo := by
        rw [hdrop_eq]; exact findCRLFCRLF_append_some hf
      rw [hf2]
      dsimp
      have hp13 : (bytes1.drop (scanStart + fo)).head? = some 13 := by
        rcases findCRLFCRLF_some_spec hf with ⟨_, htake4, _⟩
        have h1 : (bytes1.drop (scanStart + fo)).take 4 = [13, 10, 13, 10] := by
          simpa [List.drop_drop, Nat.add_comm] using htake4
        cases hpd : bytes1.drop (scanStart + fo) with
        | nil => simp [hpd] at h1
        | cons x xs => simp [hpd] at h1; simp [h1.1]
      cases hf13 : findFirstByte 13 bytes1 with
      | none =>
        exfalso
        have hmem : (13 : UInt8) ∈ bytes1 := by
          apply List.mem_of_getElem?
          rw [← List.head?_drop]
          exact hp13
        exact findFirstByte_none_spec hf13 13 hmem rfl
      | some r =>
        have hf13_2 : findFirstByte 13 ((bytes1 ++ bytes2).take served2) = some r := by
          rw [htake_eq]; exact findFirstByte_append_some hf13
        rw [hf13] at hok
        rw [hf13_2]
        exact hok
    | none =>
      simp [hf] at hok
      split at hok <;> contradiction
termination_by bytes1.length - served1
decreasing_by
  simp [requestReadScratchByteCount]
  omega

theorem readHeaderSection_append_ok (bytes1 bytes2 : List UInt8) {endIdx : Nat}
    (hok : readHeaderSection bytes1 = .ok endIdx) :
    readHeaderSection (bytes1 ++ bytes2) = .ok endIdx := by
  unfold readHeaderSection at hok ⊢
  cases hbe : bytes1.isEmpty with
  | true => simp [hbe] at hok
  | false =>
    simp [hbe] at hok
    have hbe2 : (bytes1 ++ bytes2).isEmpty = false := by
      cases bytes1 with
      | nil => simp at hbe
      | cons _ _ => simp
    simp [hbe2]
    have hrel :
        (min bytes1.length requestReadScratchByteCount < bytes1.length ∧
          min (bytes1.length + bytes2.length) requestReadScratchByteCount =
            min bytes1.length requestReadScratchByteCount) ∨
        (min bytes1.length requestReadScratchByteCount = bytes1.length ∧
          bytes1.length ≤ min (bytes1.length + bytes2.length) requestReadScratchByteCount ∧
          min (bytes1.length + bytes2.length) requestReadScratchByteCount ≤ bytes1.length + bytes2.length) := by
      by_cases hlt : requestReadScratchByteCount < bytes1.length
      · left; omega
      · right; omega
    exact readHeaderSectionLoop_append_ok bytes1 bytes2 0
      (min bytes1.length requestReadScratchByteCount)
      (min (bytes1.length + bytes2.length) requestReadScratchByteCount)
      endIdx (Nat.zero_le _) (Nat.min_le_left _ _) hrel hok

theorem takeLine_append_some {pref extra line after : List UInt8}
    (h : takeLine pref = some (line, after)) :
    takeLine (pref ++ extra) = some (line, after ++ extra) := by
  have hsp := takeLine_spec h
  rcases hsp with ⟨rfl, hlen, h13⟩
  simpa [List.append_assoc] using takeLine_exact line (after ++ extra) h13 hlen

theorem readTrailers_append_ok (tail extra body : List UInt8) (cnt bytesTot : Nat) {outBody : List UInt8}
    (h : readTrailers tail body cnt bytesTot = .ok outBody []) :
    readTrailers (tail ++ extra) body cnt bytesTot = .ok outBody extra := by
  unfold readTrailers at h ⊢
  split at h
  · contradiction
  · rename_i line afterLine htl
    have htl_drop := takeLine_drop_lt htl
    have htl2 := takeLine_append_some (extra := extra) htl
    split
    · next hnone => rw [htl2] at hnone; contradiction
    · next line2 after2 htl2' =>
      rw [htl2] at htl2'
      injection htl2' with hp
      cases hp
      by_cases hemp : line.isEmpty
      · simp [hemp] at h ⊢
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · by_cases hctl : !noStrayControlByte line
        · simp [hemp, hctl] at h
        · by_cases hbytes : bytesTot + line.length > requestMaximumTrailerSectionByteCount
          · simp [hemp, hctl, hbytes] at h
          · by_cases hcnt : cnt + 1 > requestMaximumTrailerCount
            · simp [hemp, hctl, hbytes, hcnt] at h
            · simp [hemp, hctl, hbytes, hcnt] at h ⊢
              exact readTrailers_append_ok afterLine extra body (cnt + 1) (bytesTot + line.length) h
termination_by tail.length
decreasing_by
  omega

theorem readChunks_append_ok (tail extra : List UInt8) (maxBody : Nat) (accBody : List UInt8) (totalBody : Nat)
    {outBody : List UInt8}
    (h : readChunks tail maxBody accBody totalBody = .ok outBody []) :
    readChunks (tail ++ extra) maxBody accBody totalBody = .ok outBody extra := by
  unfold readChunks at h ⊢
  split at h
  · contradiction
  · rename_i line afterLine htl
    have htl_drop := takeLine_drop_lt htl
    have htl2 := takeLine_append_some (extra := extra) htl
    split
    · next hnone => rw [htl2] at hnone; contradiction
    · next line2 after2 htl2' =>
      rw [htl2] at htl2'
      injection htl2' with hp
      cases hp
      cases hcs : parseChunkSize line with
      | none => simp [hcs] at h
      | some chunkSz =>
        simp [hcs] at h ⊢
        by_cases h0 : chunkSz = 0
        · simp [h0] at h ⊢
          exact readTrailers_append_ok afterLine extra accBody 0 0 h
        · simp [h0] at h ⊢
          by_cases hnb : totalBody + chunkSz.toNat > maxBody
          · simp [hnb] at h
          · by_cases hns : afterLine.length < chunkSz.toNat + 2
            · simp [hnb, hns] at h
            · simp [hnb, hns] at h
              split at h
              · rename_i nextRest heq_nr
                have hlen_nr : (afterLine.drop chunkSz.toNat).length = 2 + nextRest.length := by
                  change _ = _; rw [heq_nr]; simp; omega
                rw [List.length_drop] at hlen_nr
                have h_dec : nextRest.length < tail.length := by omega
                have hns2 : ¬((afterLine ++ extra).length < chunkSz.toNat + 2) := by
                  rw [List.length_append]; omega
                have htake_d : (afterLine ++ extra).take chunkSz.toNat = afterLine.take chunkSz.toNat := by
                  rw [List.take_append_of_le_length (by omega)]
                have hdrop_d : (afterLine ++ extra).drop chunkSz.toNat = 13 :: 10 :: (nextRest ++ extra) := by
                  rw [List.drop_append_of_le_length (by omega), heq_nr]
                  simp
                simp only [hnb, ↓reduceIte]
                split
                · exfalso; exact hns2 (by rw [List.length_append]; omega)
                · rw [hdrop_d, htake_d]
                  exact readChunks_append_ok nextRest extra maxBody (accBody ++ afterLine.take chunkSz.toNat) (totalBody + chunkSz.toNat) h
              · contradiction
termination_by tail.length
decreasing_by
  exact h_dec

theorem readMessageBody_append_ok (tail extra : List UInt8) (maxBody : Nat) (h : ParsedHead) {body : List UInt8}
    (hok : readMessageBody tail maxBody h = .ok body []) :
    readMessageBody (tail ++ extra) maxBody h = .ok body extra := by
  unfold readMessageBody at hok ⊢
  dsimp at hok ⊢
  by_cases hte : countHeader h.headers teHeaderName > 0
  · simp [hte] at hok ⊢
    by_cases hcl : countHeader h.headers clHeaderName > 0
    · simp [hcl] at hok
    · cases hv : h.reqLine.version with
      | http10 =>
        have hne : (HttpVersion.http10 != HttpVersion.http11) = true := rfl
        simp [hcl, hv, hne] at hok
      | http11 =>
        have hne : (HttpVersion.http11 != HttpVersion.http11) = false := rfl
        simp [hcl, hv, hne] at hok ⊢
        by_cases hchk : eqIgnoreCase (getHeader h.headers teHeaderName) chunkedBytes
        · simp [hchk] at hok ⊢
          exact readChunks_append_ok tail extra maxBody [] 0 hok
        · simp [hchk] at hok
  · simp [hte] at hok ⊢
    by_cases hcl : countHeader h.headers clHeaderName > 0
    · simp [hcl] at hok ⊢
      unfold readContentLengthBody at hok ⊢
      cases hpcl : parseContentLength (getHeader h.headers clHeaderName) with
      | none => simp [hpcl] at hok
      | some cl =>
        simp [hpcl] at hok ⊢
        split at hok
        · contradiction
        · rename_i hnb
          split at hok
          · contradiction
          · rename_i hns
            simp at hok
            rcases hok with ⟨rfl, hdrop⟩
            have hcl_nn := (parseContentLength_range hpcl).1
            have hle_tail : cl.toNat ≤ tail.length := by omega
            have hns2_nat : ¬((tail ++ extra).length < cl.toNat) := by
              rw [List.length_append]; omega
            simp only [hnb, ↓reduceIte]
            split
            · exfalso; exact hns2_nat (by omega)
            · rw [List.take_append_of_le_length hle_tail, List.drop_append_of_le_length hle_tail,
                List.drop_eq_nil_iff.mpr hdrop]
              rfl
    · simp [hcl] at hok ⊢
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem readRequest_pipeline_compose (bytes1 bytes2 : List UInt8) (maxBody1 maxBody2 : Nat)
    {req1 req2 : ParsedRequest}
    (h1 : readRequest bytes1 maxBody1 = .ok req1)
    (hfull1 : req1.consumed = bytes1.length)
    (h2 : readRequest bytes2 maxBody2 = .ok req2) :
    readRequest (bytes1 ++ bytes2) maxBody1 = .ok req1 ∧
    readRequest ((bytes1 ++ bytes2).drop req1.consumed) maxBody2 = .ok req2 := by
  have hdrop_rem : (bytes1 ++ bytes2).drop req1.consumed = bytes2 := by
    rw [hfull1]
    exact List.drop_left' rfl
  refine ⟨?_, by rw [hdrop_rem]; exact h2⟩
  unfold readRequest at h1 ⊢
  cases hrs : readHeaderSection bytes1 with
  | error _ => simp [hrs] at h1
  | ok sectionEnd =>
    simp [hrs] at h1
    cases hph : parseHead (bytes1.take sectionEnd) with
    | none => simp [hph] at h1
    | some head =>
      simp [hph] at h1
      cases hmb : readMessageBody (bytes1.drop (sectionEnd + 4)) maxBody1 head with
      | malformed => simp [hmb] at h1
      | tooLarge => simp [hmb] at h1
      | ok body remaining =>
        simp [hmb] at h1
        subst h1
        dsimp at hfull1
        have hmbb := readMessageBody_bounds hmb
        have hrem_le : remaining.length ≤ (bytes1.drop (sectionEnd + 4)).length := hmbb.2.1
        have hsec_bytes := (readHeaderSection_bounds hrs).2
        have hrem_zero : remaining = [] := by
          apply List.length_eq_zero_iff.mp
          rw [List.length_drop] at hrem_le
          omega
        subst hrem_zero
        have hrs_app := readHeaderSection_append_ok bytes1 bytes2 hrs
        have htake_app : (bytes1 ++ bytes2).take sectionEnd = bytes1.take sectionEnd := by
          rw [List.take_append_of_le_length (by omega)]
        have hdrop_app : (bytes1 ++ bytes2).drop (sectionEnd + 4) = bytes1.drop (sectionEnd + 4) ++ bytes2 := by
          rw [List.drop_append_of_le_length hsec_bytes]
        have hmb_app := readMessageBody_append_ok (bytes1.drop (sectionEnd + 4)) bytes2 maxBody1 head hmb
        simp [hrs_app, htake_app, hph, hdrop_app, hmb_app]

-- ============================================================
-- 6. Conformance Vectors (curated + bounded exhaustive)
-- ============================================================

structure VectorSpec where
  rawBytes : List UInt8
  maxBodyBytes : Nat
  deriving Repr

def repByte (n : Nat) (b : UInt8) : List UInt8 :=
  List.replicate n b

def mkReq (line headers body : String) : List UInt8 :=
  bytesOf line ++ [13, 10] ++ bytesOf headers ++ [13, 10] ++ bytesOf body

def curatedVectors : List VectorSpec := [
  -- Empty and truncated head
  ⟨[], requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "\n\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.0\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Valid minimal HTTP/1.0 and HTTP/1.1
  ⟨bytesOf "GET / HTTP/1.0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.0\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nhost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHOST: \t a \t \r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Request line spaces and versions
  ⟨bytesOf " GET / HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1 \r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET  / HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1 extra\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / http/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.2\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/0.9\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\t\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET\t/ HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Method tokens
  ⟨bytesOf "POST /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "PUT /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "DELETE /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "PATCH /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "HEAD /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "OPTIONS /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "!#$%&'*+-.^_`|~09azAZ /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "G(T /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "G:T /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "G/T /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "G\x7fT /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "G\x80T /x HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Targets and path segment ceilings
  ⟨bytesOf "GET /// HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a/b HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a//b HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a/ HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a?k=v&m=1 HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a? HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a?k=1?2 HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a#frag HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /1/2/3/4/5/6/7/8/9/10/11/12 HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /1/2/3/4/5/6/7/8/9/10/11/12/13 HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a\tb HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a\x7fb HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /caf\xc3\xa9 HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET http://example.com/ HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "OPTIONS * HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Header lines, bare CR/LF, control bytes, obs-fold, singletons
  ⟨bytesOf "GET /a HTTP/1.1\rXHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\rX\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\nb\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\n\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nX-Nul: a" ++ [0] ++ bytesOf "b\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nX-Del: a" ++ [127] ++ bytesOf "b\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nX-Obs: a" ++ [128, 255] ++ bytesOf "b\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nX-Tab: a\tb\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\n folded: 1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\n\tfolded: 1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nContent-Length : 0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nNoColon\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\n: val\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nBad/Name: 1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /a HTTP/1.0\r\nHost: a\r\nHost: b\r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Framing, Content-Length, and anti-smuggling
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: \r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: \r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nContent-Length: 0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\nContent-Length: 5\r\n\r\nhello", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\nContent-Length: 5\r\n\r\n5\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, identity\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: identity\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: Chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 0005\r\n\r\nhello", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: +5\r\n\r\nhello", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: -5\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 0x5\r\n\r\nhello", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5, 5\r\n\r\nhello", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 9223372036854775807\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 9223372036854775808\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhell", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhelloGET /next HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello", 4⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nContent-Length: 0\r\n\r\n", 0⟩,

  -- Chunked bodies, extensions, trailers, and sanity bounds
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n00\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0;end=1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n3\r\nbye\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\na\r\n0123456789\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\nA\r\n0123456789\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;foo=bar\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;\t\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;a\nb\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;a" ++ [0] ++ bytesOf "b\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5;a" ++ [127] ++ bytesOf "b\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5 ;a\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0x5\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n+5\r\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n;ext\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n1000000000000000\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n100000000000000f\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n1000000000000010\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n8000000000000000\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\rXhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\nhello\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhelloXX0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhell\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\n", 4⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n3\r\nyes\r\n0\r\n\r\n", 4⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n2\r\nyo\r\n0\r\n\r\n", 4⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\nGET /next HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-Sum: 1\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-Sum: a\tb\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-Sum: a\nb\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-Sum: a\rb\r\n\r\n", requestHeadVectorBodyByteLimit⟩,

  -- Exact ceilings: request line (8192 vs 8193), header count (100 vs 101), header bytes (65536 vs 65537), chunk line (8192 vs 8193)
  ⟨bytesOf "GET /" ++ repByte 8178 97 ++ bytesOf " HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET /" ++ repByte 8179 97 ++ bytesOf " HTTP/1.1\r\nHost: a\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\n" ++ (List.range 99).foldl (fun acc _ => acc ++ bytesOf "X-H: 1\r\n") [] ++ bytesOf "\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\n" ++ (List.range 100).foldl (fun acc _ => acc ++ bytesOf "X-H: 1\r\n") [] ++ bytesOf "\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX-Big: " ++ repByte (65536 - 32) 97 ++ bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX-Big: " ++ repByte (65535 - 32) 97 ++ bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX-Big: " ++ repByte (65537 - 32) 97 ++ bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX-Big: " ++ repByte 65600 97, requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked, chunked\r\n\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.0\r\nTransfer-Encoding: gzip\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nExpect: 100-continue\r\nContent-Length: 2\r\n\r\nhi", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.0\r\nExpect: 100-continue\r\nContent-Length: 2\r\n\r\nhi", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST /a HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n" ++
    (List.range 8).foldl (fun acc _ => acc ++ bytesOf "1000000000000000\r\n") [] ++ bytesOf "0\r\n\r\n",
    requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0;" ++ repByte 8190 97 ++ bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0;" ++ repByte 8191 97 ++ bytesOf "\r\n\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n" ++ (List.range 100).foldl (fun acc _ => acc ++ bytesOf "X-T: 1\r\n") [] ++ bytesOf "\r\n", requestHeadVectorBodyByteLimit⟩,
  ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n" ++ (List.range 101).foldl (fun acc _ => acc ++ bytesOf "X-T: 1\r\n") [] ++ bytesOf "\r\n", requestHeadVectorBodyByteLimit⟩
]

def gridRequestLineVectors : List VectorSpec :=
  let methods := ["GET", "G(T", ""]
  let targets := ["/", "/a?b=1", "a"]
  let versions := ["HTTP/1.0", "HTTP/1.1", "HTTP/1.2"]
  let eols := ["\r\n", "\n", "\r"]
  let hosts := ["", "Host: a\r\n", "Host: a\r\nHost: b\r\n"]
  methods.flatMap fun m =>
    targets.flatMap fun t =>
      versions.flatMap fun v =>
        eols.flatMap fun eol =>
          hosts.map fun h =>
            let raw := bytesOf (m ++ " " ++ t ++ " " ++ v ++ eol ++ h ++ "\r\n")
            ⟨raw, requestHeadVectorBodyByteLimit⟩

def gridFramingVectors : List VectorSpec :=
  let versions := ["HTTP/1.0", "HTTP/1.1"]
  let cls := ["", "Content-Length: 2\r\n", "Content-Length: 0\r\n", "Content-Length: \r\n", "Content-Length: +2\r\n"]
  let tes := ["", "Transfer-Encoding: chunked\r\n", "Transfer-Encoding: Chunked\r\n", "Transfer-Encoding: gzip, chunked\r\n", "Transfer-Encoding: \r\n"]
  let payloads := ["", "ab", "2\r\nab\r\n0\r\n\r\n"]
  versions.flatMap fun v =>
    cls.flatMap fun cl =>
      tes.flatMap fun te =>
        payloads.map fun p =>
          let raw := bytesOf ("POST /f " ++ v ++ "\r\nHost: h\r\n" ++ cl ++ te ++ "\r\n" ++ p)
          ⟨raw, requestHeadVectorBodyByteLimit⟩

def gridControlByteVectors : List VectorSpec :=
  let probeBytes : List UInt8 := [9, 13, 10, 0, 1, 31, 32, 127, 128]
  let c0 := probeBytes.map fun b =>
    ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX" ++ [b] ++ bytesOf "N: 1\r\n\r\n", requestHeadVectorBodyByteLimit⟩
  let c1 := probeBytes.map fun b =>
    ⟨bytesOf "GET / HTTP/1.1\r\nHost: a\r\nX-V: x" ++ [b] ++ bytesOf "y\r\n\r\n", requestHeadVectorBodyByteLimit⟩
  let c2 := probeBytes.map fun b =>
    ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2;k" ++ [b] ++ bytesOf "v\r\nok\r\n0\r\n\r\n", requestHeadVectorBodyByteLimit⟩
  let c3 := probeBytes.map fun b =>
    ⟨bytesOf "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\nX-T: a" ++ [b] ++ bytesOf "b\r\n\r\n", requestHeadVectorBodyByteLimit⟩
  c0 ++ c1 ++ c2 ++ c3

def gridKeepAliveVectors : List VectorSpec :=
  let versions := ["HTTP/1.0", "HTTP/1.1"]
  let conns := [
    "",
    "Connection: close\r\n",
    "Connection: keep-alive\r\n",
    "Connection: foo, CLOSE\r\n",
    "Connection: close, keep-alive\r\n",
    "Connection: keep-alive\r\nConnection: close\r\n"
  ]
  versions.flatMap fun v =>
    conns.map fun c =>
      ⟨bytesOf ("GET /k " ++ v ++ "\r\nHost: a\r\n" ++ c ++ "\r\n"), requestHeadVectorBodyByteLimit⟩

def allVectors : List VectorSpec :=
  curatedVectors ++ gridRequestLineVectors ++ gridFramingVectors ++ gridControlByteVectors ++ gridKeepAliveVectors

-- ============================================================
-- 7. Generated C3 Conformance Test
-- ============================================================

def c3HttpVersion : HttpVersion → String
  | .http10 => "HttpVersion.HTTP_1_0"
  | .http11 => "HttpVersion.HTTP_1_1"

def c3RefusalKind : RequestRefusalKind → String
  | .none => "RequestRefusalKind.NONE"
  | .bodyTooLarge => "RequestRefusalKind.BODY_TOO_LARGE"
  | .requestLineTooLong => "RequestRefusalKind.REQUEST_LINE_TOO_LONG"
  | .headerSectionTooLarge => "RequestRefusalKind.HEADER_SECTION_TOO_LARGE"
  | .headerPhaseTimedOut => "RequestRefusalKind.HEADER_PHASE_TIMED_OUT"
  | .bodyPhaseTimedOut => "RequestRefusalKind.BODY_PHASE_TIMED_OUT"
  | .arenaExhausted => "RequestRefusalKind.ARENA_EXHAUSTED"

def emitVectorEntry (v : VectorSpec) : String :=
  let res := readRequest v.rawBytes v.maxBodyBytes
  match res with
  | .error r =>
    "\t{\n" ++
    "\t\t.raw_bytes = " ++ c3Bytes v.rawBytes ++ ",\n" ++
    "\t\t.max_body_bytes = " ++ c3Long (Int.ofNat v.maxBodyBytes) ++ ",\n" ++
    "\t\t.accepted = " ++ c3Bool false ++ ",\n" ++
    "\t\t.refusal_kind = " ++ c3RefusalKind r ++ ",\n" ++
    "\t\t.method = \"\",\n" ++
    "\t\t.target_path = \"\",\n" ++
    "\t\t.query_string = \"\",\n" ++
    "\t\t.http_version = HttpVersion.HTTP_1_0,\n" ++
    "\t\t.path_part_count = 0L,\n" ++
    "\t\t.header_count = 0L,\n" ++
    "\t\t.keep_alive = false,\n" ++
    "\t\t.body_bytes = \"\",\n" ++
    "\t\t.consumed_byte_count = 0L,\n" ++
    "\t},"
  | .ok req =>
    "\t{\n" ++
    "\t\t.raw_bytes = " ++ c3Bytes v.rawBytes ++ ",\n" ++
    "\t\t.max_body_bytes = " ++ c3Long (Int.ofNat v.maxBodyBytes) ++ ",\n" ++
    "\t\t.accepted = " ++ c3Bool true ++ ",\n" ++
    "\t\t.refusal_kind = RequestRefusalKind.NONE,\n" ++
    "\t\t.method = " ++ c3Bytes req.method ++ ",\n" ++
    "\t\t.target_path = " ++ c3Bytes req.targetPath ++ ",\n" ++
    "\t\t.query_string = " ++ c3Bytes req.queryString ++ ",\n" ++
    "\t\t.http_version = " ++ c3HttpVersion req.version ++ ",\n" ++
    "\t\t.path_part_count = " ++ c3Long (Int.ofNat req.pathPartCount) ++ ",\n" ++
    "\t\t.header_count = " ++ c3Long (Int.ofNat req.headers.length) ++ ",\n" ++
    "\t\t.keep_alive = " ++ c3Bool req.keepAlive ++ ",\n" ++
    "\t\t.body_bytes = " ++ c3Bytes req.body ++ ",\n" ++
    "\t\t.consumed_byte_count = " ++ c3Long (Int.ofNat req.consumed) ++ ",\n" ++
    "\t},"

def renderC3Test (vecs : List VectorSpec) : String :=
  let entries := String.intercalate "\n" (vecs.map emitVectorEntry)
  let countStr := toString vecs.length
  "module foundation::http;\n\n" ++
  "import std::core::string;\n" ++
  "import std::time;\n\n" ++
  "const sz LEAN_REQUESTHEAD_BODY_BYTE_LIMIT = " ++ toString requestHeadVectorBodyByteLimit ++ ";\n\n" ++
  "struct LeanRequestHeadVector\n" ++
  "{\n" ++
  "\tString raw_bytes;\n" ++
  "\tlong max_body_bytes;\n" ++
  "\tbool accepted;\n" ++
  "\tRequestRefusalKind refusal_kind;\n" ++
  "\tString method;\n" ++
  "\tString target_path;\n" ++
  "\tString query_string;\n" ++
  "\tHttpVersion http_version;\n" ++
  "\tlong path_part_count;\n" ++
  "\tlong header_count;\n" ++
  "\tbool keep_alive;\n" ++
  "\tString body_bytes;\n" ++
  "\tlong consumed_byte_count;\n" ++
  "}\n\n" ++
  "const LeanRequestHeadVector[" ++ countStr ++ "] LEAN_REQUEST_HEAD_VECTORS = {\n" ++
  entries ++ "\n" ++
  "};\n\n" ++
  "fn void check_the_lean_request_head_vector(sz index, LeanRequestHeadVector vector)\n" ++
  "{\n" ++
  "\t@pool()\n" ++
  "\t{\n" ++
  "\t\tCannedRequestBytes canned = { .bytes = vector.raw_bytes };\n" ++
  "\t\tRequestReader* reader = create_the_request_reader(&canned, &serve_the_canned_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(reader);\n" ++
  "\t\tRequest* request = read_the_request(reader, (sz)vector.max_body_bytes) ?? null;\n" ++
  "\t\tassert(reader.last_refusal_kind == vector.refusal_kind, \"vector %d: refusal kind\", index);\n" ++
  "\t\tif (vector.accepted)\n" ++
  "\t\t{\n" ++
  "\t\t\tassert(request != null, \"vector %d: expected accept\", index);\n" ++
  "\t\t\tassert(get_the_method(request) == vector.method, \"vector %d: method\", index);\n" ++
  "\t\t\tassert(get_the_path(request) == vector.target_path, \"vector %d: target_path\", index);\n" ++
  "\t\t\tassert(get_the_query_string(request) == vector.query_string, \"vector %d: query_string\", index);\n" ++
  "\t\t\tassert(request.http_version == vector.http_version, \"vector %d: http_version\", index);\n" ++
  "\t\t\tassert((long)request.path_part_count == vector.path_part_count, \"vector %d: path_part_count\", index);\n" ++
  "\t\t\tassert((long)request.header_pairs.len == vector.header_count, \"vector %d: header_count\", index);\n" ++
  "\t\t\tassert(request.keep_alive == vector.keep_alive, \"vector %d: keep_alive\", index);\n" ++
  "\t\t\tassert(get_the_body(request) == vector.body_bytes, \"vector %d: body_bytes\", index);\n" ++
  "\t\t\tassert((long)reader.consumed_byte_count == vector.consumed_byte_count, \"vector %d: consumed_byte_count\", index);\n" ++
  "\t\t}\n" ++
  "\t\telse\n" ++
  "\t\t{\n" ++
  "\t\t\tassert(request == null, \"vector %d: expected refusal\", index);\n" ++
  "\t\t}\n" ++
  "\t};\n" ++
  "}\n\n" ++
  "fn void lean_request_head_conformance() @test\n" ++
  "{\n" ++
  "\tforeach (index, vector : LEAN_REQUEST_HEAD_VECTORS)\n" ++
  "\t{\n" ++
  "\t\tcheck_the_lean_request_head_vector((sz)index, vector);\n" ++
  "\t}\n" ++
  "}\n\n" ++
  "struct LeanChunkedRequestSource\n" ++
  "{\n" ++
  "\tString bytes;\n" ++
  "\tsz served_byte_count;\n" ++
  "\tsz chunk_byte_limit;\n" ++
  "\tint mode;\n" ++
  "\tString continue_sent;\n" ++
  "}\n\n" ++
  "fn sz? serve_the_lean_chunked_request_bytes(void* source_context, char[] destination, Duration maximum_wait)\n" ++
  "{\n" ++
  "\t(void)maximum_wait;\n" ++
  "\tLeanChunkedRequestSource* source = (LeanChunkedRequestSource*)source_context;\n" ++
  "\tif (source.mode == 1 && source.served_byte_count > 0)\n" ++
  "\t{\n" ++
  "\t\treturn REQUEST_SOURCE_TIMED_OUT~;\n" ++
  "\t}\n" ++
  "\tif (source.mode == 2 && source.served_byte_count > 0)\n" ++
  "\t{\n" ++
  "\t\treturn REQUEST_SOURCE_TIMED_OUT~;\n" ++
  "\t}\n" ++
  "\tif (source.mode == 4)\n" ++
  "\t{\n" ++
  "\t\treturn REQUEST_SOURCE_TIMED_OUT~;\n" ++
  "\t}\n" ++
  "\tif (source.mode == 3)\n" ++
  "\t{\n" ++
  "\t\treturn REQUEST_SOURCE_FAILED~;\n" ++
  "\t}\n" ++
  "\tif (source.served_byte_count >= source.bytes.len)\n" ++
  "\t{\n" ++
  "\t\treturn 0;\n" ++
  "\t}\n" ++
  "\tsz remaining = source.bytes.len - source.served_byte_count;\n" ++
  "\tsz take_count = min(remaining, min(destination.len, source.chunk_byte_limit));\n" ++
  "\tmem::copy(destination.ptr, source.bytes.ptr + source.served_byte_count, take_count);\n" ++
  "\tsource.served_byte_count = source.served_byte_count + take_count;\n" ++
  "\treturn take_count;\n" ++
  "}\n\n" ++
  "fn sz? capture_the_lean_continue_bytes(void* sink_context, String bytes)\n" ++
  "{\n" ++
  "\tLeanChunkedRequestSource* source = (LeanChunkedRequestSource*)sink_context;\n" ++
  "\tsource.continue_sent = bytes;\n" ++
  "\treturn bytes.len;\n" ++
  "}\n\n" ++
  "fn void lean_request_head_chunked_schedule_and_pipelining_conformance() @test\n" ++
  "{\n" ++
  "\t@pool()\n" ++
  "\t{\n" ++
  "\t\tchar[] filler = mem::talloc_array(char, 65536 - 32);\n" ++
  "\t\tforeach (&c : filler)\n" ++
  "\t\t{\n" ++
  "\t\t\t*c = 'a';\n" ++
  "\t\t}\n" ++
  "\t\tString ok_65536 = string::tformat(\"GET / HTTP/1.1\\r\\nHost: a\\r\\nX-Big: %s\\r\\n\\r\\n\", (String)filler);\n" ++
  "\t\tassert(ok_65536.len == 65540, \"65536 section plus 4-byte CRLFCRLF\");\n" ++
  "\t\tsz[5] schedules = { 1, 7, 13, 64, 4096 };\n" ++
  "\t\tforeach (chunk_limit : schedules)\n" ++
  "\t\t{\n" ++
  "\t\t\tLeanChunkedRequestSource ok_src = { .bytes = ok_65536, .chunk_byte_limit = chunk_limit };\n" ++
  "\t\t\tRequestReader* ok_reader = create_the_request_reader(&ok_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\t\tdefer dispose_the_request_reader(ok_reader);\n" ++
  "\t\t\tRequest* ok_req = read_the_request(ok_reader, LEAN_REQUESTHEAD_BODY_BYTE_LIMIT) ?? null;\n" ++
  "\t\t\tassert(ok_req != null, \"65536 section accepts under small read chunks\");\n" ++
  "\t\t\tassert(ok_reader.last_refusal_kind == RequestRefusalKind.NONE, \"65536 chunked no refusal\");\n" ++
  "\t\t}\n" ++
  "\t\tString too_big_65537 = string::tformat(\"GET / HTTP/1.1\\r\\nHost: a\\r\\nX-Big: a%s\\r\\n\\r\\n\", (String)filler);\n" ++
  "\t\tLeanChunkedRequestSource bad_src = { .bytes = too_big_65537, .chunk_byte_limit = 7 };\n" ++
  "\t\tRequestReader* bad_reader = create_the_request_reader(&bad_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(bad_reader);\n" ++
  "\t\tRequest* bad_req = read_the_request(bad_reader, LEAN_REQUESTHEAD_BODY_BYTE_LIMIT) ?? null;\n" ++
  "\t\tassert(bad_req == null, \"65537 section refuses under small read chunks\");\n" ++
  "\t\tassert(bad_reader.last_refusal_kind == RequestRefusalKind.HEADER_SECTION_TOO_LARGE, \"65537 chunked header too large\");\n\n" ++
  "\t\tString pipelined = \"GET /one HTTP/1.1\\r\\nHost: a\\r\\n\\r\\nPOST /two HTTP/1.1\\r\\nHost: a\\r\\nContent-Length: 5\\r\\n\\r\\nhelloPOST /three HTTP/1.1\\r\\nHost: a\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n3\\r\\nbye\\r\\n0\\r\\n\\r\\n\";\n" ++
  "\t\tLeanChunkedRequestSource pipe_src = { .bytes = pipelined, .chunk_byte_limit = 11 };\n" ++
  "\t\tRequestReader* pipe_reader = create_the_request_reader(&pipe_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(pipe_reader);\n" ++
  "\t\tRequest* r1 = read_the_request(pipe_reader, LEAN_REQUESTHEAD_BODY_BYTE_LIMIT) ?? null;\n" ++
  "\t\tassert(r1 != null && get_the_path(r1) == \"/one\" && get_the_body(r1) == \"\", \"pipelined req 1\");\n" ++
  "\t\tRequest* r2 = read_the_request(pipe_reader, LEAN_REQUESTHEAD_BODY_BYTE_LIMIT) ?? null;\n" ++
  "\t\tassert(r2 != null && get_the_path(r2) == \"/two\" && get_the_body(r2) == \"hello\", \"pipelined req 2\");\n" ++
  "\t\tRequest* r3 = read_the_request(pipe_reader, LEAN_REQUESTHEAD_BODY_BYTE_LIMIT) ?? null;\n" ++
  "\t\tassert(r3 != null && get_the_path(r3) == \"/three\" && get_the_body(r3) == \"bye\", \"pipelined req 3\");\n\n" ++
  "\t\tString big_sum = \"POST /sum HTTP/1.1\\r\\nHost: a\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n1000000000000000\\r\\n0\\r\\n\\r\\n\";\n" ++
  "\t\tLeanChunkedRequestSource sum_src = { .bytes = big_sum, .chunk_byte_limit = 4096 };\n" ++
  "\t\tRequestReader* sum_reader = create_the_request_reader(&sum_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(sum_reader);\n" ++
  "\t\tRequest* sum_req = read_the_request(sum_reader, sz::max) ?? null;\n" ++
  "\t\tassert(sum_req == null, \"2^60 truncated chunked sum with sz::max limit refuses\");\n" ++
  "\t\tassert(sum_reader.last_refusal_kind == RequestRefusalKind.NONE, \"truncated 2^60 chunk stops at EOF without accepting\");\n\n" ++
  "\t\tString large_two_chunk = \"POST /sum HTTP/1.1\\r\\nHost: a\\r\\nTransfer-Encoding: chunked\\r\\n\\r\\n4\\r\\nabcd\\r\\n1000000000000000\\r\\n0\\r\\n\\r\\n\";\n" ++
  "\t\tLeanChunkedRequestSource two_src = { .bytes = large_two_chunk, .chunk_byte_limit = 4096 };\n" ++
  "\t\tRequestReader* two_reader = create_the_request_reader(&two_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(two_reader);\n" ++
  "\t\tRequest* two_req = read_the_request(two_reader, ((sz)1 << 60) + 3) ?? null;\n" ++
  "\t\tassert(two_req == null, \"two-chunk sum past 2^60+3 limit refuses\");\n" ++
  "\t\tassert(two_reader.last_refusal_kind == RequestRefusalKind.BODY_TOO_LARGE, \"two-chunk sum past 2^60+3 refuses as BODY_TOO_LARGE\");\n\n" ++
  "\t\tLeanChunkedRequestSource hdr_to_src = { .bytes = \"GET / HTTP/1.1\\r\\n\", .chunk_byte_limit = 5, .mode = 1 };\n" ++
  "\t\tRequestReader* hdr_to_reader = create_the_request_reader(&hdr_to_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(hdr_to_reader);\n" ++
  "\t\tassert((read_the_request(hdr_to_reader, 1024) ?? null) == null, \"header timeout refused\");\n" ++
  "\t\tassert(hdr_to_reader.last_refusal_kind == RequestRefusalKind.HEADER_PHASE_TIMED_OUT, \"header timeout refusal kind\");\n\n" ++
  "\t\tLeanChunkedRequestSource idle_to_src = { .bytes = \"GET / HTTP/1.1\\r\\n\", .chunk_byte_limit = 5, .mode = 4 };\n" ++
  "\t\tRequestReader* idle_to_reader = create_the_request_reader(&idle_to_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(idle_to_reader);\n" ++
  "\t\tassert((read_the_request(idle_to_reader, 1024) ?? null) == null, \"idle arrival timeout refused\");\n" ++
  "\t\tassert(idle_to_reader.last_refusal_kind == RequestRefusalKind.NONE, \"idle arrival timeout keeps NONE refusal\");\n\n" ++
  "\t\tLeanChunkedRequestSource body_to_src = { .bytes = \"POST / HTTP/1.1\\r\\nHost: a\\r\\nContent-Length: 10\\r\\n\\r\\nab\", .chunk_byte_limit = 50, .mode = 2 };\n" ++
  "\t\tRequestReader* body_to_reader = create_the_request_reader(&body_to_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(body_to_reader);\n" ++
  "\t\tassert((read_the_request(body_to_reader, 1024) ?? null) == null, \"body timeout refused\");\n" ++
  "\t\tassert(body_to_reader.last_refusal_kind == RequestRefusalKind.BODY_PHASE_TIMED_OUT, \"body timeout refusal kind\");\n\n" ++
  "\t\tLeanChunkedRequestSource fail_src = { .bytes = \"\", .chunk_byte_limit = 8, .mode = 3 };\n" ++
  "\t\tRequestReader* fail_reader = create_the_request_reader(&fail_src, &serve_the_lean_chunked_request_bytes, null);\n" ++
  "\t\tdefer dispose_the_request_reader(fail_reader);\n" ++
  "\t\tassert((read_the_request(fail_reader, 1024) ?? null) == null, \"source fail refused\");\n" ++
  "\t\tassert(fail_reader.last_refusal_kind == RequestRefusalKind.NONE, \"source fail refusal kind\");\n\n" ++
  "\t\tLeanChunkedRequestSource cont11_src = { .bytes = \"POST /c HTTP/1.1\\r\\nHost: a\\r\\nExpect: 100-Continue\\r\\nContent-Length: 2\\r\\n\\r\\nhi\", .chunk_byte_limit = 1024 };\n" ++
  "\t\tRequestReader* cont11_reader = create_the_request_reader(&cont11_src, &serve_the_lean_chunked_request_bytes, &capture_the_lean_continue_bytes);\n" ++
  "\t\tdefer dispose_the_request_reader(cont11_reader);\n" ++
  "\t\tRequest* c11 = read_the_request(cont11_reader, 1024) ?? null;\n" ++
  "\t\tassert(c11 != null && cont11_src.continue_sent == \"HTTP/1.1 100 Continue\\r\\n\\r\\n\", \"HTTP/1.1 100-continue written\");\n\n" ++
  "\t\tLeanChunkedRequestSource cont10_src = { .bytes = \"POST /c HTTP/1.0\\r\\nExpect: 100-continue\\r\\nContent-Length: 2\\r\\n\\r\\nhi\", .chunk_byte_limit = 1024 };\n" ++
  "\t\tRequestReader* cont10_reader = create_the_request_reader(&cont10_src, &serve_the_lean_chunked_request_bytes, &capture_the_lean_continue_bytes);\n" ++
  "\t\tdefer dispose_the_request_reader(cont10_reader);\n" ++
  "\t\tRequest* c10 = read_the_request(cont10_reader, 1024) ?? null;\n" ++
  "\t\tassert(c10 != null && cont10_src.continue_sent.len == 0, \"HTTP/1.0 100-continue suppressed\");\n" ++
  "\t};\n" ++
  "}\n"

def generated : List (String × String) :=
  [("lean_requesthead_conformance_test.c3", renderC3Test allVectors)]

end HttpServerSpec.RequestHead
