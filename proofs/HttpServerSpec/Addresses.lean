import HttpServerSpec.Emit

namespace HttpServerSpec.Addresses

open HttpServerSpec.Emit

/-!
  Formal model, declarative specification, proofs, and C3 conformance vector
  generator for `src/rate_limiter.c3` address handling:
  - IPv4/IPv6 text parsing into `AddressKey` (including `::ffff:a.b.c.d` folding)
  - Public-unicast classification (including `100.64.0.0/10`)
  - Trusted-proxy CIDR entry parsing and prefix matching
  - Rate-limiter bucket key (`/64` for IPv6)
  - Rightmost public `x-forwarded-for` selection
-/

-- ============================================================================
-- 1. Executable Model (byte-for-byte mirror of src/rate_limiter.c3)
-- ============================================================================

inductive AddressKind where
  | empty
  | ipv4
  | ipv6
  deriving DecidableEq, Repr, Inhabited

def AddressKind.byteCount : AddressKind → Nat
  | .empty => 0
  | .ipv4 => 4
  | .ipv6 => 16

def AddressKind.bitCount (k : AddressKind) : Nat :=
  k.byteCount * 8

structure AddressKey where
  bytes : List UInt8
  kind : AddressKind
  deriving DecidableEq, Repr, Inhabited

def emptyAddressKey : AddressKey :=
  { bytes := List.replicate 16 0, kind := .empty }

def addressKeyEq (a b : AddressKey) : Bool :=
  if a.kind != b.kind then false
  else if a.kind == .empty then true
  else a.bytes.take a.kind.byteCount == b.bytes.take b.kind.byteCount

def theIpv4MappedPrefixBytes : List UInt8 :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff]

def isAsciiDigit (b : UInt8) : Bool :=
  48 ≤ b.toNat && b.toNat ≤ 57

def isAsciiXdigit (b : UInt8) : Bool :=
  (48 ≤ b.toNat && b.toNat ≤ 57) || (65 ≤ b.toNat && b.toNat ≤ 70) || (97 ≤ b.toNat && b.toNat ≤ 102)

def isAsciiBlank (b : UInt8) : Bool :=
  b == 32 || b == 9

def isTrimWhitespace (b : UInt8) : Bool :=
  b == 32 || b == 10 || b == 9 || b == 13 || b == 12 || b == 11

def hexValue (b : UInt8) : Nat :=
  if 48 ≤ b.toNat && b.toNat ≤ 57 then b.toNat - 48
  else if 65 ≤ b.toNat && b.toNat ≤ 70 then b.toNat - 55
  else if 97 ≤ b.toNat && b.toNat ≤ 102 then b.toNat - 87
  else 255

def trimLeftBytes (bs : List UInt8) (pred : UInt8 → Bool) : List UInt8 :=
  match bs with
  | [] => []
  | b :: rest => if pred b then trimLeftBytes rest pred else b :: rest

def trimRightBytes (bs : List UInt8) (pred : UInt8 → Bool) : List UInt8 :=
  (trimLeftBytes bs.reverse pred).reverse

def trimBytes (bs : List UInt8) (pred : UInt8 → Bool) : List UInt8 :=
  trimRightBytes (trimLeftBytes bs pred) pred

def parseIpv4Loop (rest : List UInt8) (comps : List UInt8) (compCount : Nat) (cur : Int) :
    Option AddressKey :=
  match rest with
  | [] =>
      if cur < 0 || compCount != 3 then none
      else
        let finalComps := comps ++ [cur.toNat.toUInt8]
        some { bytes := finalComps ++ List.replicate 12 0, kind := .ipv4 }
  | b :: tail =>
      if b == 46 then
        if cur < 0 || compCount ≥ 4 then none
        else parseIpv4Loop tail (comps ++ [cur.toNat.toUInt8]) (compCount + 1) (-1)
      else if !isAsciiDigit b then none
      else if cur == 0 then none
      else
        let baseCur : Int := if cur < 0 then 0 else cur
        let nextCur : Int := baseCur * 10 + ((b.toNat : Int) - 48)
        if nextCur > 255 then none
        else parseIpv4Loop tail comps compCount nextCur

def parseTheIpv4TextIntoTheKey (address : List UInt8) : Option AddressKey :=
  parseIpv4Loop address [] 0 (-1)

def c3ToUShortHexDigits (bs : List UInt8) (acc : Nat) : Option UInt16 :=
  match bs with
  | [] => some (UInt16.ofNat acc)
  | b :: rest =>
      if isAsciiBlank b then
        if rest.all isAsciiBlank then some (UInt16.ofNat acc) else none
      else
        let hv := hexValue b
        if hv ≥ 16 then none
        else
          let next := acc * 16 + hv
          if next > 65535 then none
          else c3ToUShortHexDigits rest next

def c3ToUShortHex (bs : List UInt8) : Option UInt16 :=
  let s := trimLeftBytes bs isAsciiBlank
  match s with
  | [] => none
  | b :: rest =>
      if b == 45 then none
      else if b == 43 then
        match rest with
        | [] => none
        | c :: _ => if isAsciiBlank c then none else c3ToUShortHexDigits rest 0
      else
        c3ToUShortHexDigits (b :: rest) 0

def firstColonOrDotOffset (bs : List UInt8) : Option (Nat × Bool) :=
  match bs with
  | [] => none
  | b :: rest =>
      if b == 46 then some (0, true)
      else if b == 58 then some (0, false)
      else
        match firstColonOrDotOffset rest with
        | none => none
        | some (idx, isDot) => some (idx + 1, isDot)

theorem firstColonOrDotOffset_lt : ∀ {bs : List UInt8} {idx : Nat} {isDot : Bool},
    firstColonOrDotOffset bs = some (idx, isDot) → idx < bs.length
  | [], _, _, h => by simp [firstColonOrDotOffset] at h
  | b :: rest, idx, isDot, h => by
      simp only [firstColonOrDotOffset] at h
      split at h
      · cases h; simp
      · split at h
        · cases h; simp
        · cases hRec : firstColonOrDotOffset rest with
          | none => simp [hRec] at h
          | some p =>
              simp [hRec] at h
              obtain ⟨rfl, rfl⟩ := h
              have ih := firstColonOrDotOffset_lt hRec
              simp [List.length_cons]
              omega

def encodeUInt16GroupsBE : List UInt16 → List UInt8
  | [] => []
  | g :: gs => (g.toNat / 256).toUInt8 :: (g.toNat % 256).toUInt8 :: encodeUInt16GroupsBE gs

def finishIpv6Key (headVals tailVals : List UInt16) (compIdx : Int) : Option AddressKey :=
  let explicitCount := headVals.length + tailVals.length
  let validCount := if compIdx ≥ 0 then explicitCount ≤ 7 else explicitCount = 8
  if validCount then
    let zeroCount := 8 - explicitCount
    let groups := headVals ++ List.replicate zeroCount 0 ++ tailVals
    some { bytes := encodeUInt16GroupsBE groups, kind := .ipv6 }
  else none

def parseIpv6Loop (bs : List UInt8) (cursor : Nat) (headVals tailVals : List UInt16)
    (compIdx : Int) : Option AddressKey :=
  if hOut : cursor ≥ bs.length then
    finishIpv6Key headVals tailVals compIdx
  else
    let curByte := bs[cursor]'(Nat.lt_of_not_le hOut)
    if curByte == 58 then
      if compIdx ≥ 0 then none
      else
        let nextComp : Int := (headVals.length : Int)
        let nextCursor := cursor + 1
        if nextCursor == bs.length then
          finishIpv6Key headVals tailVals nextComp
        else
          parseIpv6Loop bs nextCursor headVals tailVals nextComp
    else
      let slice := bs.drop cursor
      match firstColonOrDotOffset slice with
      | some (_, true) =>
          let group := slice
          match parseTheIpv4TextIntoTheKey group with
          | none => none
          | some tailKey =>
              let explicitCount := headVals.length + tailVals.length
              let maxExplicit := if compIdx ≥ 0 then 5 else 6
              if explicitCount > maxExplicit then none
              else
                let hi := UInt16.ofNat ((tailKey.bytes.getD 0 0).toNat * 256 + (tailKey.bytes.getD 1 0).toNat)
                let lo := UInt16.ofNat ((tailKey.bytes.getD 2 0).toNat * 256 + (tailKey.bytes.getD 3 0).toNat)
                finishIpv6Key headVals (tailVals ++ [hi, lo]) compIdx
      | some (delOff, false) =>
          let group := slice.take delOff
          if group.length == 0 || group.length > 4 then none
          else if !(isAsciiXdigit (group.getD 0 0) && isAsciiXdigit (group.getD (group.length - 1) 0)) then none
          else
            match c3ToUShortHex group with
            | none => none
            | some gVal =>
                let nextCursor := cursor + delOff + 1
                if nextCursor ≥ bs.length then none
                else
                  if compIdx ≥ 0 then
                    if tailVals.length ≥ 8 then none
                    else parseIpv6Loop bs nextCursor headVals (tailVals ++ [gVal]) compIdx
                  else
                    if headVals.length ≥ 8 then none
                    else parseIpv6Loop bs nextCursor (headVals ++ [gVal]) tailVals compIdx
      | none =>
          let group := slice
          if group.length == 0 || group.length > 4 then none
          else if !(isAsciiXdigit (group.getD 0 0) && isAsciiXdigit (group.getD (group.length - 1) 0)) then none
          else
            match c3ToUShortHex group with
            | none => none
            | some gVal =>
                if compIdx ≥ 0 then
                  if tailVals.length ≥ 8 then none
                  else parseIpv6Loop bs bs.length headVals (tailVals ++ [gVal]) compIdx
                else
                  if headVals.length ≥ 8 then none
                  else parseIpv6Loop bs bs.length (headVals ++ [gVal]) tailVals compIdx
termination_by bs.length - cursor
decreasing_by
  all_goals omega

def parseTheIpv6TextIntoTheKey (address : List UInt8) : Option AddressKey :=
  match address with
  | [] => none
  | b0 :: rest =>
      if b0 == 58 then
        match rest with
        | [] => none
        | b1 :: tail =>
            if b1 != 58 then none
            else if tail.isEmpty then some { bytes := List.replicate 16 0, kind := .ipv6 }
            else parseIpv6Loop address 2 [] [] 0
      else
        parseIpv6Loop address 0 [] [] (-1)

def parseTheAddress (address : List UInt8) : Option AddressKey :=
  let trimmed := trimLeftBytes address isAsciiBlank
  if trimmed.isEmpty then none
  else
    match parseTheIpv4TextIntoTheKey trimmed with
    | some k => some k
    | none =>
        match parseTheIpv6TextIntoTheKey trimmed with
        | none => none
        | some k6 =>
            if k6.bytes.take 12 == theIpv4MappedPrefixBytes then
              some { bytes := k6.bytes.drop 12 ++ k6.bytes.drop 4, kind := .ipv4 }
            else
              some k6

def checkIfTheIpv4IsPublicUnicast (bytes : List UInt8) : Bool :=
  let b0 := bytes.getD 0 0
  let b1 := bytes.getD 1 0
  let b2 := bytes.getD 2 0
  if b0 == 0 || b0 ≥ 240 then false
  else if b0 == 127 then false
  else if b0 == 10 then false
  else if b0 == 100 && (b1 &&& 0xc0) == 64 then false
  else if b0 == 172 && (b1 &&& 0xf0) == 16 then false
  else if b0 == 192 && b1 == 168 then false
  else if b0 == 169 && b1 == 254 then false
  else if b0 ≥ 224 then false
  else if b0 == 192 && b1 == 0 && b2 == 2 then false
  else if b0 == 198 && b1 == 51 && b2 == 100 then false
  else if b0 == 203 && b1 == 0 && b2 == 113 then false
  else true

def readSegment16BE (bytes : List UInt8) (segIdx : Nat) : Nat :=
  (bytes.getD (segIdx * 2) 0).toNat * 256 + (bytes.getD (segIdx * 2 + 1) 0).toNat

def checkIfTheIpv6IsPublicUnicast (bytes : List UInt8) : Bool :=
  let seg0 := readSegment16BE bytes 0
  let seg1 := readSegment16BE bytes 1
  if seg0 == 0 then false
  else if (seg0 &&& 0xff00) == 0xff00 then false
  else if (seg0 &&& 0xffc0) == 0xfe80 then false
  else if (seg0 &&& 0xfe00) == 0xfc00 then false
  else if seg0 == 0x2001 && seg1 == 0x0db8 then false
  else true

def checkIfTheAddressIsPublicUnicast (key : AddressKey) : Bool :=
  if key.kind == .empty then false
  else if key.kind == .ipv4 then checkIfTheIpv4IsPublicUnicast key.bytes
  else checkIfTheIpv6IsPublicUnicast key.bytes

def buildTheBucketKey (callerKey : AddressKey) : AddressKey :=
  if callerKey.kind == .ipv6 then
    { bytes := callerKey.bytes.take 8 ++ List.replicate 8 0, kind := .ipv6 }
  else callerKey

def splitOnByteGo (bs : List UInt8) (sep : UInt8) (cur : List UInt8) : List (List UInt8) :=
  match bs with
  | [] => [cur.reverse]
  | b :: rest =>
      if b == sep then cur.reverse :: splitOnByteGo rest sep []
      else splitOnByteGo rest sep (b :: cur)

def splitOnByte (bs : List UInt8) (sep : UInt8) : List (List UInt8) :=
  splitOnByteGo bs sep []

def findRightmostPublic (entriesRev : List (List UInt8)) : Option AddressKey :=
  match entriesRev with
  | [] => none
  | entry :: rest =>
      let trimmed := trimBytes entry isTrimWhitespace
      if trimmed.isEmpty then findRightmostPublic rest
      else
        match parseTheAddress trimmed with
        | some candidate =>
            if checkIfTheAddressIsPublicUnicast candidate then some candidate
            else findRightmostPublic rest
        | none => findRightmostPublic rest

def getTheRightmostPublicAddressFromTheForwardeds (forwardeds : List UInt8) : Option AddressKey :=
  findRightmostPublic (splitOnByte forwardeds 44).reverse

structure TrustedProxyEntry where
  bytes : List UInt8
  kind : AddressKind
  prefixBitCount : Nat
  deriving DecidableEq, Repr, Inhabited

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def c3ToLongDigits (bs : List UInt8) (isNeg : Bool) (acc : Int) : Option Int :=
  match bs with
  | [] => some acc
  | b :: rest =>
      if !isAsciiDigit b then none
      else
        let d : Int := (b.toNat : Int) - 48
        let next : Int := if isNeg then acc * 10 - d else acc * 10 + d
        if next < int64Min || next > int64Max then none
        else c3ToLongDigits rest isNeg next

def readTheWholeNumberFromTheTextSpan (text : List UInt8) : Option Int :=
  match text with
  | [] => none
  | b :: rest =>
      if b == 43 then
        if rest.isEmpty || !rest.all isAsciiDigit then none
        else c3ToLongDigits rest false 0
      else if b == 45 then
        if rest.isEmpty || !rest.all isAsciiDigit then none
        else c3ToLongDigits rest true 0
      else
        if !text.all isAsciiDigit then none
        else c3ToLongDigits text false 0

def firstByteIndex (bs : List UInt8) (target : UInt8) : Option Nat :=
  match bs with
  | [] => none
  | b :: rest =>
      if b == target then some 0
      else
        match firstByteIndex rest target with
        | none => none
        | some idx => some (idx + 1)

def readOneTrustedProxyEntry (entry : List UInt8) : Option TrustedProxyEntry :=
  let (addressPart, prefixOpt) : List UInt8 × Option (Option Nat) :=
    match firstByteIndex entry 47 with
    | none => (entry, some none)
    | some slashIdx =>
        let addr := entry.take slashIdx
        let pfx := entry.drop (slashIdx + 1)
        if pfx.isEmpty then (addr, none)
        else
          match readTheWholeNumberFromTheTextSpan pfx with
          | none => (addr, none)
          | some n =>
              if n < 0 || n > 128 then (addr, none)
              else (addr, some (some n.toNat))
  match prefixOpt with
  | none => none
  | some pOpt =>
      match parseTheAddress addressPart with
      | none => none
      | some proxyKey =>
          let addrBits := proxyKey.kind.bitCount
          let resolved := pOpt.getD addrBits
          if resolved > addrBits then none
          else some { bytes := proxyKey.bytes, kind := proxyKey.kind, prefixBitCount := resolved }

def checkIfTheAddressIsUnderTheProxyEntry (addr : AddressKey) (entry : TrustedProxyEntry) : Bool :=
  if addr.kind != entry.kind then false
  else
    let wholeBytes := entry.prefixBitCount / 8
    let remBits := entry.prefixBitCount % 8
    if addr.bytes.take wholeBytes != entry.bytes.take wholeBytes then false
    else if remBits == 0 then true
    else
      let mask : UInt8 := ((0xff <<< (8 - remBits)) &&& 0xff).toUInt8
      (addr.bytes.getD wholeBytes 0 &&& mask) == (entry.bytes.getD wholeBytes 0 &&& mask)

def renderU8Dec (b : UInt8) : List UInt8 :=
  let n := b.toNat
  if n ≥ 100 then
    [UInt8.ofNat (48 + n / 100), UInt8.ofNat (48 + (n / 10) % 10), UInt8.ofNat (48 + n % 10)]
  else if n ≥ 10 then
    [UInt8.ofNat (48 + n / 10), UInt8.ofNat (48 + n % 10)]
  else
    [UInt8.ofNat (48 + n)]

def hexLowerChar (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

def renderU16Hex (v : Nat) : List UInt8 :=
  let n := v % 65536
  let d0 := n / 4096
  let d1 := (n / 256) % 16
  let d2 := (n / 16) % 16
  let d3 := n % 16
  if n ≥ 4096 then [hexLowerChar d0, hexLowerChar d1, hexLowerChar d2, hexLowerChar d3]
  else if n ≥ 256 then [hexLowerChar d1, hexLowerChar d2, hexLowerChar d3]
  else if n ≥ 16 then [hexLowerChar d2, hexLowerChar d3]
  else [hexLowerChar d3]

def joinBytesSep (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => x ++ [sep] ++ joinBytesSep sep xs

def renderTheAddressKey (k : AddressKey) : Option (List UInt8) :=
  match k.kind with
  | .empty => none
  | .ipv4 =>
      some (renderU8Dec (k.bytes.getD 0 0) ++ [46] ++ renderU8Dec (k.bytes.getD 1 0) ++ [46] ++
        renderU8Dec (k.bytes.getD 2 0) ++ [46] ++ renderU8Dec (k.bytes.getD 3 0))
  | .ipv6 =>
      let gs := (List.range 8).map fun i => renderU16Hex (readSegment16BE k.bytes i)
      some (joinBytesSep 58 gs)

def toUpperAscii (b : UInt8) : UInt8 :=
  if 97 ≤ b.toNat && b.toNat ≤ 122 then b - 32 else b

def eqAsciiIgnoreCase (a b : List UInt8) : Bool :=
  a.map toUpperAscii == b.map toUpperAscii

def cfConnectingIpHeaderName : List UInt8 :=
  [99, 102, 45, 99, 111, 110, 110, 101, 99, 116, 105, 110, 103, 45, 105, 112]

def xForwardedForHeaderName : List UInt8 :=
  [120, 45, 102, 111, 114, 119, 97, 114, 100, 101, 100, 45, 102, 111, 114]

def countAddrHeader (headers : List (List UInt8 × List UInt8)) (name : List UInt8) : Nat :=
  (headers.filter (fun p => eqAsciiIgnoreCase p.1 name)).length

def getAddrHeader (headers : List (List UInt8 × List UInt8)) (name : List UInt8) : List UInt8 :=
  match headers.find? (fun p => eqAsciiIgnoreCase p.1 name) with
  | some p => p.2
  | none => []

def checkIfThePeerMayNameTheCaller (proxies : List TrustedProxyEntry) (peerAddress : List UInt8) : Bool :=
  match parseTheAddress peerAddress with
  | none => false
  | some peerKey =>
      if proxies.isEmpty then !checkIfTheAddressIsPublicUnicast peerKey
      else proxies.any (fun entry => checkIfTheAddressIsUnderTheProxyEntry peerKey entry)

def findRightmostPublicXffHeader : List (List UInt8 × List UInt8) → Option AddressKey
  | [] => none
  | (name, val) :: rest =>
      if !eqAsciiIgnoreCase name xForwardedForHeaderName || val.isEmpty then
        findRightmostPublicXffHeader rest
      else
        match getTheRightmostPublicAddressFromTheForwardeds val with
        | some k => some k
        | none => findRightmostPublicXffHeader rest

def findTheCallerAddress (hasRequest trustProxy : Bool) (headers : List (List UInt8 × List UInt8))
    (proxies : List TrustedProxyEntry) (peerAddress : List UInt8) : AddressKey :=
  let peerKey := (parseTheAddress peerAddress).getD emptyAddressKey
  if !hasRequest || !trustProxy || !checkIfThePeerMayNameTheCaller proxies peerAddress then
    peerKey
  else
    let cfOpt : Option AddressKey :=
      if countAddrHeader headers cfConnectingIpHeaderName == 1 then
        match parseTheAddress (getAddrHeader headers cfConnectingIpHeaderName) with
        | some edgeKey => if checkIfTheAddressIsPublicUnicast edgeKey then some edgeKey else none
        | none => none
      else none
    match cfOpt with
    | some k => k
    | none =>
        match findRightmostPublicXffHeader headers.reverse with
        | some k => k
        | none => peerKey

-- ============================================================================
-- 2. Declarative Specifications (independent of imperative loops)
-- ============================================================================

def hexFoldNat (bs : List UInt8) (acc : Nat) : Nat :=
  bs.foldl (fun a b => a * 16 + hexValue b) acc

def decFoldNat (bs : List UInt8) (acc : Nat) : Nat :=
  bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc

def validIpv4Octet (bs : List UInt8) : Bool :=
  (bs == [48]) ||
  (1 ≤ bs.length && bs.length ≤ 3 && bs.getD 0 0 != 48 &&
    bs.all isAsciiDigit && decFoldNat bs 0 ≤ 255)

def parseIpv4Spec (bs : List UInt8) : Option AddressKey :=
  match splitOnByte bs 46 with
  | [o0, o1, o2, o3] =>
      if validIpv4Octet o0 && validIpv4Octet o1 && validIpv4Octet o2 && validIpv4Octet o3 then
        some {
          bytes := [
            (decFoldNat o0 0).toUInt8,
            (decFoldNat o1 0).toUInt8,
            (decFoldNat o2 0).toUInt8,
            (decFoldNat o3 0).toUInt8
          ] ++ List.replicate 12 0,
          kind := .ipv4
        }
      else none
  | _ => none

def validHexGroup (bs : List UInt8) (v : UInt16) : Prop :=
  1 ≤ bs.length ∧ bs.length ≤ 4 ∧ bs.all isAsciiXdigit = true ∧ v.toNat = hexFoldNat bs 0

def joinColon : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => x ++ [58] ++ joinColon xs

def Ipv6TextSpec (bs : List UInt8) (k : AddressKey) : Prop :=
  k.kind = .ipv6 ∧ k.bytes.length = 16 ∧
  ∃ (headTexts : List (List UInt8)) (headVals : List UInt16)
    (tailTexts : List (List UInt8)) (tailHexVals : List UInt16)
    (ipv4Tail : Option (List UInt8 × AddressKey)) (hasCompression : Bool),
    headTexts.length = headVals.length ∧
    (∀ i, i < headTexts.length → validHexGroup (headTexts.getD i []) (headVals.getD i 0)) ∧
    tailTexts.length = tailHexVals.length ∧
    (∀ i, i < tailTexts.length → validHexGroup (tailTexts.getD i []) (tailHexVals.getD i 0)) ∧
    (match ipv4Tail with
     | none => True
     | some (v4bs, v4k) => parseIpv4Spec v4bs = some v4k) ∧
    let tailVals := tailHexVals ++ match ipv4Tail with
      | none => []
      | some (_, v4k) => [
          UInt16.ofNat ((v4k.bytes.getD 0 0).toNat * 256 + (v4k.bytes.getD 1 0).toNat),
          UInt16.ofNat ((v4k.bytes.getD 2 0).toNat * 256 + (v4k.bytes.getD 3 0).toNat)
        ]
    (if hasCompression then
      headVals.length + tailVals.length ≤ 7 ∧
      let rightParts := tailTexts ++ match ipv4Tail with | none => [] | some (v4bs, _) => [v4bs]
      bs = joinColon headTexts ++ [58, 58] ++ joinColon rightParts
    else
      headVals.length + tailVals.length = 8 ∧
      tailHexVals = [] ∧
      let allParts := headTexts ++ match ipv4Tail with | none => [] | some (v4bs, _) => [v4bs]
      bs = joinColon allParts) ∧
    k.bytes = encodeUInt16GroupsBE
      (headVals ++ List.replicate (8 - (headVals.length + tailVals.length)) 0 ++ tailVals)

def bytes4ToNat32 (bs : List UInt8) : Nat :=
  (bs.getD 0 0).toNat * 16777216 +
  (bs.getD 1 0).toNat * 65536 +
  (bs.getD 2 0).toNat * 256 +
  (bs.getD 3 0).toNat

def bytes16ToNat128Go : List UInt8 → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | b :: rest, fuel + 1 => b.toNat * (256 ^ fuel) + bytes16ToNat128Go rest fuel

def bytes16ToNat128 (bs : List UInt8) : Nat :=
  bytes16ToNat128Go bs 16

def inCidrV4 (bs net : List UInt8) (plen : Nat) : Bool :=
  (bytes4ToNat32 bs / (2 ^ (32 - plen))) == (bytes4ToNat32 net / (2 ^ (32 - plen)))

def inCidrV6 (bs net : List UInt8) (plen : Nat) : Bool :=
  (bytes16ToNat128 bs / (2 ^ (128 - plen))) == (bytes16ToNat128 net / (2 ^ (128 - plen)))

def isPublicUnicastV4Spec (bs : List UInt8) : Bool :=
  !(inCidrV4 bs [0, 0, 0, 0] 8 ||
    inCidrV4 bs [10, 0, 0, 0] 8 ||
    inCidrV4 bs [100, 64, 0, 0] 10 ||
    inCidrV4 bs [127, 0, 0, 0] 8 ||
    inCidrV4 bs [169, 254, 0, 0] 16 ||
    inCidrV4 bs [172, 16, 0, 0] 12 ||
    inCidrV4 bs [192, 0, 2, 0] 24 ||
    inCidrV4 bs [192, 168, 0, 0] 16 ||
    inCidrV4 bs [198, 51, 100, 0] 24 ||
    inCidrV4 bs [203, 0, 113, 0] 24 ||
    inCidrV4 bs [224, 0, 0, 0] 4 ||
    inCidrV4 bs [240, 0, 0, 0] 4)

def isPublicUnicastV6Spec (bs : List UInt8) : Bool :=
  !(inCidrV6 bs (List.replicate 16 0) 16 ||
    inCidrV6 bs (0xff :: List.replicate 15 0) 8 ||
    inCidrV6 bs (0xfe :: 0x80 :: List.replicate 14 0) 10 ||
    inCidrV6 bs (0xfc :: List.replicate 15 0) 7 ||
    inCidrV6 bs (0x20 :: 0x01 :: 0x0d :: 0xb8 :: List.replicate 12 0) 32)

def cidrMatchSpec (addr : AddressKey) (entry : TrustedProxyEntry) : Bool :=
  if addr.kind != entry.kind then false
  else
    match addr.kind with
    | .empty => true
    | .ipv4 => inCidrV4 addr.bytes entry.bytes entry.prefixBitCount
    | .ipv6 => inCidrV6 addr.bytes entry.bytes entry.prefixBitCount

def xffEntryPublic (entry : List UInt8) : Option AddressKey :=
  let trimmed := trimBytes entry isTrimWhitespace
  if trimmed.isEmpty then none
  else
    match parseTheAddress trimmed with
    | some k => if checkIfTheAddressIsPublicUnicast k then some k else none
    | none => none

def RightmostPublicSpec (forwardeds : List UInt8) (res : Option AddressKey) : Prop :=
  let entries := splitOnByte forwardeds 44
  match res with
  | none => ∀ i (hi : i < entries.length), xffEntryPublic (entries[i]'hi) = none
  | some k =>
      ∃ (i : Nat) (hi : i < entries.length),
        xffEntryPublic (entries[i]'hi) = some k ∧
        ∀ (j : Nat) (hj : j < entries.length), i < j → xffEntryPublic (entries[j]'hj) = none

-- ============================================================================
-- 3. Theorems
-- ============================================================================

-- 3A. Hex & Whole Number Helpers

theorem hexValue_lt_16 {b : UInt8} (h : isAsciiXdigit b = true) : hexValue b < 16 := by
  simp only [isAsciiXdigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [hexValue]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · have hCond : (decide (48 ≤ b.toNat) && decide (b.toNat ≤ 57)) = true := by
      simp [h1, h2]
    simp only [hCond, ↓reduceIte]; omega
  · have hC1 : (decide (48 ≤ b.toNat) && decide (b.toNat ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hC2 : (decide (65 ≤ b.toNat) && decide (b.toNat ≤ 70)) = true := by
      simp [h1, h2]
    simp only [hC1, Bool.false_eq_true, ↓reduceIte, hC2]; omega
  · have hC1 : (decide (48 ≤ b.toNat) && decide (b.toNat ≤ 57)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hC2 : (decide (65 ≤ b.toNat) && decide (b.toNat ≤ 70)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have hC3 : (decide (97 ≤ b.toNat) && decide (b.toNat ≤ 102)) = true := by
      simp [h1, h2]
    simp only [hC1, hC2, Bool.false_eq_true, ↓reduceIte, hC3]; omega

theorem hexValue_ge_16_of_not_xdigit {b : UInt8} (h : isAsciiXdigit b = false) :
    hexValue b ≥ 16 := by
  simp only [isAsciiXdigit, Bool.or_eq_false_iff] at h
  simp only [hexValue, h.1.1, h.1.2, h.2, Bool.false_eq_true, ↓reduceIte]
  omega

theorem not_blank_of_xdigit {b : UInt8} (h : isAsciiXdigit b = true) : isAsciiBlank b = false := by
  simp only [isAsciiXdigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [isAsciiBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  have hNe : b.toNat ≠ 32 ∧ b.toNat ≠ 9 := by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega
  constructor <;> intro hEq <;> subst hEq <;> simp at hNe

theorem not_sign_of_xdigit {b : UInt8} (h : isAsciiXdigit b = true) :
    b ≠ 43 ∧ b ≠ 45 := by
  simp only [isAsciiXdigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hNe : b.toNat ≠ 43 ∧ b.toNat ≠ 45 := by
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega
  constructor <;> intro hEq <;> subst hEq <;> simp at hNe

theorem c3ToUShortHexDigits_sound : ∀ (bs : List UInt8) (acc : Nat) (v : UInt16),
    c3ToUShortHexDigits bs acc = some v →
    acc ≤ 65535 →
    (bs.all isAsciiBlank = false ∨ bs = []) →
    (∀ b ∈ bs, isAsciiBlank b = false) →
    bs.all isAsciiXdigit = true ∧ v.toNat = hexFoldNat bs acc
  | [], acc, v, h, hAcc, _, _ => by
      simp only [c3ToUShortHexDigits, Option.some.injEq] at h
      subst h
      simp [hexFoldNat, Nat.mod_eq_of_lt (by omega : acc < 65536)]
  | b :: rest, acc, v, h, hAcc, _, hNoBlank => by
      have hbNoBlank : isAsciiBlank b = false := hNoBlank b (by simp)
      simp only [c3ToUShortHexDigits, hbNoBlank, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · simp at h
      · rename_i hHv
        have hXd : isAsciiXdigit b = true := by
          by_cases hx : isAsciiXdigit b = true
          · exact hx
          · exfalso
            have hNot : isAsciiXdigit b = false := Bool.eq_false_iff.mpr hx
            have hGe := hexValue_ge_16_of_not_xdigit hNot
            omega
        split at h
        · simp at h
        · rename_i hLe
          have hNextLe : acc * 16 + hexValue b ≤ 65535 := by omega
          have hRestNoBlank : ∀ x ∈ rest, isAsciiBlank x = false :=
            fun x hx => hNoBlank x (by simp [hx])
          have hRestCases : rest.all isAsciiBlank = false ∨ rest = [] := by
            cases rest with
            | nil => right; rfl
            | cons r rs =>
                left
                have hr := hRestNoBlank r (by simp)
                simp [List.all_cons, hr]
          obtain ⟨hAllRest, hVal⟩ := c3ToUShortHexDigits_sound rest (acc * 16 + hexValue b) v h
            hNextLe hRestCases hRestNoBlank
          refine ⟨by simp [List.all_cons, hXd, hAllRest], ?_⟩
          simpa [hexFoldNat, List.foldl_cons] using hVal

theorem c3ToUShortHexDigits_complete : ∀ (bs : List UInt8) (acc : Nat),
    bs.all isAsciiXdigit = true →
    acc * (16 ^ bs.length) + (16 ^ bs.length - 1) ≤ 65535 →
    c3ToUShortHexDigits bs acc = some (UInt16.ofNat (hexFoldNat bs acc))
  | [], acc, _, hBound => by
      simp [c3ToUShortHexDigits, hexFoldNat]
  | b :: rest, acc, hAll, hBound => by
      simp only [List.all_cons, Bool.and_eq_true] at hAll
      obtain ⟨hb, hRest⟩ := hAll
      have hbNoBlank : isAsciiBlank b = false := not_blank_of_xdigit hb
      have hHvLt : hexValue b < 16 := hexValue_lt_16 hb
      have hPowPos : 16 ^ rest.length ≥ 1 := Nat.one_le_pow _ _ (by omega)
      have hLen : (b :: rest).length = rest.length + 1 := by simp
      rw [hLen, Nat.pow_succ] at hBound
      have h1 : (acc * 16 + hexValue b) * 16 ^ rest.length ≤ (acc * 16 + 15) * 16 ^ rest.length :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (acc * 16 + 15) * 16 ^ rest.length + (16 ^ rest.length - 1) =
          acc * 16 * 16 ^ rest.length + (16 ^ rest.length * 16 - 1) := by
        rw [Nat.add_mul, Nat.mul_comm 15 (16 ^ rest.length)]
        omega
      have h3 : acc * 16 * 16 ^ rest.length = acc * (16 ^ rest.length * 16) := by
        rw [Nat.mul_assoc, Nat.mul_comm 16 (16 ^ rest.length)]
      have hNextBound : (acc * 16 + hexValue b) * 16 ^ rest.length + (16 ^ rest.length - 1) ≤ 65535 := by
        have hSum := Nat.add_le_add h1 (Nat.le_refl (16 ^ rest.length - 1))
        rw [h2, h3] at hSum
        exact Nat.le_trans hSum hBound
      have hNextLe : acc * 16 + hexValue b ≤ 65535 := by
        have h3 : (acc * 16 + hexValue b) * 1 ≤ (acc * 16 + hexValue b) * 16 ^ rest.length :=
          Nat.mul_le_mul_left _ hPowPos
        omega
      simp only [c3ToUShortHexDigits, hbNoBlank, Bool.false_eq_true, ↓reduceIte]
      have hHvNotGe : ¬ hexValue b ≥ 16 := by omega
      have hNextNotGt : ¬ acc * 16 + hexValue b > 65535 := by omega
      simp only [hHvNotGe, ↓reduceIte, hNextNotGt]
      simpa [hexFoldNat, List.foldl_cons] using
        c3ToUShortHexDigits_complete rest (acc * 16 + hexValue b) hRest hNextBound

theorem c3ToUShortHex_eq_strictHex {bs : List UInt8}
    (hLen1 : 1 ≤ bs.length) (hLen4 : bs.length ≤ 4)
    (hFirst : isAsciiXdigit (bs.getD 0 0) = true)
    (hLast : isAsciiXdigit (bs.getD (bs.length - 1) 0) = true) :
    ∀ v : UInt16, c3ToUShortHex bs = some v ↔
      bs.all isAsciiXdigit = true ∧ v.toNat = hexFoldNat bs 0 := by
  intro v
  cases bs with
  | nil => simp at hLen1
  | cons b rest =>
      have hbXd : isAsciiXdigit b = true := by simpa [List.getD] using hFirst
      have hbNB : isAsciiBlank b = false := not_blank_of_xdigit hbXd
      have ⟨hbNotPlus, hbNotMinus⟩ := not_sign_of_xdigit hbXd
      have hTrim : trimLeftBytes (b :: rest) isAsciiBlank = b :: rest := by
        simp [trimLeftBytes, hbNB]
      have hLastNB : isAsciiBlank ((b :: rest).getD ((b :: rest).length - 1) 0) = false :=
        not_blank_of_xdigit hLast
      have hCore : c3ToUShortHex (b :: rest) = c3ToUShortHexDigits (b :: rest) 0 := by
        simp [c3ToUShortHex, hTrim, hbNotMinus, hbNotPlus]
      rw [hCore]
      constructor
      · intro hSome
        by_cases hBlankMid : ∃ x ∈ b :: rest, isAsciiBlank x = true
        · exfalso
          have hFail : ∀ (xs : List UInt8) (acc : Nat),
              (∃ x ∈ xs, isAsciiBlank x = true) →
              isAsciiBlank (xs.getD (xs.length - 1) 0) = false →
              c3ToUShortHexDigits xs acc = none := by
            intro xs
            induction xs with
            | nil => intro _ ⟨x, hx, _⟩ _; simp at hx
            | cons y ys ih =>
                intro acc ⟨x, hx, hxB⟩ hyLast
                simp only [c3ToUShortHexDigits]
                by_cases hyB : isAsciiBlank y = true
                · simp only [hyB, ↓reduceIte]
                  cases ys with
                  | nil =>
                      simp [List.getD] at hyLast
                      rw [hyB] at hyLast
                      cases hyLast
                  | cons z zs =>
                      have hysLast : isAsciiBlank ((z :: zs).getD ((z :: zs).length - 1) 0) = false := by
                        simpa [List.getD, List.length_cons] using hyLast
                      have hAllFalse : (z :: zs).all isAsciiBlank = false := by
                        cases hAll : (z :: zs).all isAsciiBlank with
                        | false => rfl
                        | true =>
                            exfalso
                            have hEq : (z :: zs).getD ((z :: zs).length - 1) 0 = (z :: zs)[(z :: zs).length - 1] := by
                              simp [List.getD]
                            have hMem : (z :: zs).getD ((z :: zs).length - 1) 0 ∈ z :: zs := by
                              rw [hEq]
                              exact List.getElem_mem _
                            have := List.all_eq_true.mp hAll _ hMem
                            rw [hysLast] at this
                            cases this
                      simp [hAllFalse]
                · have hyNB : isAsciiBlank y = false := Bool.eq_false_iff.mpr hyB
                  simp only [hyNB, Bool.false_eq_true, ↓reduceIte]
                  split
                  · rfl
                  · split
                    · rfl
                    · have hMemYs : ∃ x ∈ ys, isAsciiBlank x = true := by
                        rcases List.mem_cons.mp hx with rfl | hIn
                        · rw [hxB] at hyNB; cases hyNB
                        · exact ⟨x, hIn, hxB⟩
                      have hYsLast : isAsciiBlank (ys.getD (ys.length - 1) 0) = false := by
                        cases ys with
                        | nil => obtain ⟨_, hIn, _⟩ := hMemYs; simp at hIn
                        | cons _ _ => simpa [List.getD, List.length_cons] using hyLast
                      exact ih _ hMemYs hYsLast
          have := hFail (b :: rest) 0 hBlankMid hLastNB
          rw [this] at hSome
          cases hSome
        · have hNoBlank : ∀ x ∈ b :: rest, isAsciiBlank x = false := fun x hx =>
            Bool.eq_false_iff.mpr (fun hT => hBlankMid ⟨x, hx, hT⟩)
          exact c3ToUShortHexDigits_sound (b :: rest) 0 v hSome (by omega) (Or.inl (by
            simp [List.all_cons, hbNB])) hNoBlank
      · rintro ⟨hAll, hVal⟩
        have hPow : 16 ^ (b :: rest).length ≤ 16 ^ 4 :=
          Nat.pow_le_pow_right (by omega) hLen4
        have hBound : 0 * 16 ^ (b :: rest).length + (16 ^ (b :: rest).length - 1) ≤ 65535 := by
          have : 16 ^ 4 = 65536 := by decide
          omega
        have hRes := c3ToUShortHexDigits_complete (b :: rest) 0 hAll hBound
        rw [hRes]
        congr 1
        apply UInt16.eq_of_toBitVec_eq
        apply BitVec.eq_of_toNat_eq
        have hFoldLe : ∀ (xs : List UInt8) (a : Nat),
            xs.all isAsciiXdigit = true →
            hexFoldNat xs a ≤ a * 16 ^ xs.length + (16 ^ xs.length - 1) := by
          intro xs
          induction xs with
          | nil => intro a _; simp [hexFoldNat]
          | cons y ys ih =>
              intro a hY
              simp only [List.all_cons, Bool.and_eq_true] at hY
              have hyLt := hexValue_lt_16 hY.1
              have hRec := ih (a * 16 + hexValue y) hY.2
              simp only [hexFoldNat, List.foldl_cons, List.length_cons]
              rw [Nat.pow_succ]
              have h1 : (a * 16 + hexValue y) * 16 ^ ys.length ≤ (a * 16 + 15) * 16 ^ ys.length :=
                Nat.mul_le_mul_right _ (by omega)
              have hPowPos : 16 ^ ys.length ≥ 1 := Nat.one_le_pow _ _ (by omega)
              have h2 : (a * 16 + 15) * 16 ^ ys.length + (16 ^ ys.length - 1) =
                  a * 16 * 16 ^ ys.length + (16 ^ ys.length * 16 - 1) := by
                rw [Nat.add_mul, Nat.mul_comm 15 (16 ^ ys.length)]
                omega
              have h3 : a * 16 * 16 ^ ys.length = a * (16 ^ ys.length * 16) := by
                rw [Nat.mul_assoc, Nat.mul_comm 16 (16 ^ ys.length)]
              have hSum := Nat.add_le_add h1 (Nat.le_refl (16 ^ ys.length - 1))
              rw [h2, h3] at hSum
              exact Nat.le_trans hRec hSum
        have hMod : hexFoldNat (b :: rest) 0 < 65536 := by
          have := hFoldLe (b :: rest) 0 hAll
          have : 16 ^ 4 = 65536 := by decide
          omega
        simp only [UInt16.toNat_toBitVec, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hMod]
        exact hVal.symm

theorem c3ToUShortHex_value_lt {bs : List UInt8} {v : UInt16}
    (_ : c3ToUShortHex bs = some v) : v.toNat < 65536 :=
  v.toBitVec.isLt

theorem c3ToLongDigits_bounds : ∀ (bs : List UInt8) (isNeg : Bool) (acc n : Int),
    int64Min ≤ acc → acc ≤ int64Max →
    c3ToLongDigits bs isNeg acc = some n →
    int64Min ≤ n ∧ n ≤ int64Max
  | [], _, acc, n, hMin, hMax, h => by
      simp only [c3ToLongDigits, Option.some.injEq] at h
      subst h
      exact ⟨hMin, hMax⟩
  | b :: rest, isNeg, acc, n, hMin, hMax, h => by
      simp only [c3ToLongDigits] at h
      split at h
      · simp at h
      · cases isNeg
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · simp at h
          · rename_i hB
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hB
            have h1 : int64Min ≤ acc * 10 + ((b.toNat : Int) - 48) := by omega
            have h2 : acc * 10 + ((b.toNat : Int) - 48) ≤ int64Max := by omega
            exact c3ToLongDigits_bounds rest false _ n h1 h2 h
        · simp only [↓reduceIte] at h
          split at h
          · simp at h
          · rename_i hB
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hB
            have h1 : int64Min ≤ acc * 10 - ((b.toNat : Int) - 48) := by omega
            have h2 : acc * 10 - ((b.toNat : Int) - 48) ≤ int64Max := by omega
            exact c3ToLongDigits_bounds rest true _ n h1 h2 h

theorem readTheWholeNumber_bounds {bs : List UInt8} {n : Int}
    (h : readTheWholeNumberFromTheTextSpan bs = some n) :
    int64Min ≤ n ∧ n ≤ int64Max := by
  cases bs with
  | nil => simp [readTheWholeNumberFromTheTextSpan] at h
  | cons b rest =>
      simp only [readTheWholeNumberFromTheTextSpan] at h
      split at h
      · split at h
        · simp at h
        · exact c3ToLongDigits_bounds rest false 0 n (by decide) (by decide) h
      · split at h
        · split at h
          · simp at h
          · exact c3ToLongDigits_bounds rest true 0 n (by decide) (by decide) h
        · split at h
          · simp at h
          · exact c3ToLongDigits_bounds (b :: rest) false 0 n (by decide) (by decide) h

theorem readTheWholeNumber_rejects_empty_and_bare_signs :
    readTheWholeNumberFromTheTextSpan [] = none ∧
    readTheWholeNumberFromTheTextSpan [43] = none ∧
    readTheWholeNumberFromTheTextSpan [45] = none := by
  decide

theorem c3ToLongDigits_nonneg_ge {bs : List UInt8} {acc n : Int}
    (hAcc : 0 ≤ acc) (h : c3ToLongDigits bs false acc = some n) :
    acc * ((10 ^ bs.length : Nat) : Int) ≤ n := by
  induction bs generalizing acc with
  | nil =>
      simp only [c3ToLongDigits, Option.some.injEq] at h
      subst h
      simp
  | cons b rest ih =>
      simp only [c3ToLongDigits] at h
      split at h
      · simp at h
      · rename_i hDig
        have hDig' : isAsciiDigit b = true := by
          cases hd : isAsciiDigit b <;> simp_all
        have hd0 : (0 : Int) ≤ (b.toNat : Int) - 48 := by
          simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hDig'
          omega
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · simp at h
        · have hNext : 0 ≤ acc * 10 + ((b.toNat : Int) - 48) := by omega
          have hRec := ih hNext h
          have hPowPos : (0 : Int) ≤ ((10 ^ rest.length : Nat) : Int) := Int.natCast_nonneg _
          have hMul : acc * 10 * ((10 ^ rest.length : Nat) : Int) ≤
              (acc * 10 + ((b.toNat : Int) - 48)) * ((10 ^ rest.length : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) hPowPos
          have hPowEq : ((10 ^ (b :: rest).length : Nat) : Int) =
              10 * ((10 ^ rest.length : Nat) : Int) := by
            simp only [List.length_cons, Nat.pow_succ, Int.natCast_mul]
            rw [Int.mul_comm]
            rfl
          rw [hPowEq, ← Int.mul_assoc]
          omega

theorem readTheWholeNumber_overflow_20_nonzero_digits {b : UInt8} {rest : List UInt8}
    (hb : 49 ≤ b.toNat ∧ b.toNat ≤ 57) (hLen : rest.length ≥ 19) :
    readTheWholeNumberFromTheTextSpan (b :: rest) = none := by
  cases hRes : readTheWholeNumberFromTheTextSpan (b :: rest) with
  | none => rfl
  | some n =>
      exfalso
      have hBounds := readTheWholeNumber_bounds hRes
      have hbNotPlus : (b == 43) = false := beq_false_of_ne (by
        intro hEq; subst hEq; simp at hb)
      have hbNotMinus : (b == 45) = false := beq_false_of_ne (by
        intro hEq; subst hEq; simp at hb)
      simp only [readTheWholeNumberFromTheTextSpan, hbNotPlus, hbNotMinus, Bool.false_eq_true,
        ↓reduceIte] at hRes
      split at hRes
      · simp at hRes
      · simp only [c3ToLongDigits] at hRes
        have hbDig : isAsciiDigit b = true := by simp [isAsciiDigit]; omega
        simp only [hbDig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes
        split at hRes
        · simp at hRes
        · have hMin := c3ToLongDigits_nonneg_ge (by omega) hRes
          have h10 : 10 ^ 19 ≤ 10 ^ rest.length := Nat.pow_le_pow_right (by omega) hLen
          have hPowPos : (0 : Int) ≤ ((10 ^ rest.length : Nat) : Int) := Int.natCast_nonneg _
          have hMul : 1 * ((10 ^ rest.length : Nat) : Int) ≤
              (0 * 10 + ((b.toNat : Int) - 48)) * ((10 ^ rest.length : Nat) : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) hPowPos
          have h10Int : ((10 ^ 19 : Nat) : Int) ≤ ((10 ^ rest.length : Nat) : Int) :=
            Int.ofNat_le.mpr h10
          have hMaxLt : int64Max < ((10 ^ 19 : Nat) : Int) := by decide
          omega

-- 3B. IPv4 Parsing Theorems

theorem uint8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem decFoldNat_append (xs ys : List UInt8) (a : Nat) :
    decFoldNat (xs ++ ys) a = decFoldNat ys (decFoldNat xs a) := by
  simp [decFoldNat, List.foldl_append]

theorem decFoldNat_ge_acc : ∀ (ys : List UInt8) (a : Nat),
    ys.all isAsciiDigit = true → a ≤ decFoldNat ys a
  | [], a, _ => by simp [decFoldNat]
  | b :: rest, a, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have hRec := decFoldNat_ge_acc rest (a * 10 + (b.toNat - 48)) h.2
      simp only [decFoldNat, List.foldl_cons] at hRec ⊢
      omega

theorem splitOnByteGo_head_shape (rest curRev : List UInt8) (sep : UInt8) :
    ∃ sfx tail, splitOnByteGo rest sep curRev = (curRev.reverse ++ sfx) :: tail ∧
      sfx.all (fun x => x != sep) = true := by
  induction rest generalizing curRev with
  | nil =>
      exact ⟨[], [], by simp [splitOnByteGo], by simp⟩
  | cons b tail ih =>
      simp only [splitOnByteGo]
      by_cases hSep : b == sep
      · simp only [hSep, ↓reduceIte]
        exact ⟨[], splitOnByteGo tail sep [], by simp, by simp⟩
      · have hSepF : (b == sep) = false := Bool.eq_false_iff.mpr hSep
        simp only [hSepF, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨sfx, ts, hEq, hNoSep⟩ := ih (b :: curRev)
        refine ⟨b :: sfx, ts, ?_, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hEq
        · have hbNe : (b != sep) = true := by simp [bne, hSepF]
          simp [List.all_cons, hbNe, hNoSep]

theorem validIpv4Octet_false_of_non_digit {xs : List UInt8} {b : UInt8}
    (hMem : b ∈ xs) (hNotDig : isAsciiDigit b = false) :
    validIpv4Octet xs = false := by
  simp only [validIpv4Octet, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  constructor
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro hEq
    subst hEq
    simp at hMem
    subst hMem
    simp [isAsciiDigit] at hNotDig
  · left; right
    cases hAll : xs.all isAsciiDigit with
    | false => rfl
    | true =>
        exfalso
        have := List.all_eq_true.mp hAll b hMem
        rw [hNotDig] at this
        cases this

theorem validIpv4Octet_false_of_leading_zero {xs : List UInt8}
    (hLen : xs.length ≥ 2) (hFirst : xs.getD 0 0 = 48) :
    validIpv4Octet xs = false := by
  simp only [validIpv4Octet, Bool.or_eq_false_iff]
  constructor
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro hEq
    subst hEq
    simp at hLen
  · simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    left; left; right
    exact hFirst

theorem validIpv4Octet_false_of_gt_255 {xs : List UInt8}
    (hGt : decFoldNat xs 0 > 255) :
    validIpv4Octet xs = false := by
  simp only [validIpv4Octet, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · simp only [beq_eq_false_iff_ne, ne_eq]
    intro hEq
    subst hEq
    simp [decFoldNat] at hGt
  · right; omega

def buildIpv4FromRem (comps : List UInt8) (rem : List (List UInt8)) : Option AddressKey :=
  if comps.length + rem.length == 4 && rem.all validIpv4Octet then
    some { bytes := comps ++ rem.map (fun o => (decFoldNat o 0).toUInt8) ++ List.replicate 12 0, kind := .ipv4 }
  else none

def OctetPrefixInv (curRev : List UInt8) (cur : Int) : Prop :=
  (curRev = [] ∧ cur = -1) ∨
  (curRev ≠ [] ∧ curRev.reverse.all isAsciiDigit = true ∧
    (curRev.reverse.length ≥ 2 → curRev.reverse.getD 0 0 ≠ 48) ∧
    0 ≤ cur ∧ cur ≤ 255 ∧ cur = (decFoldNat curRev.reverse 0 : Int))

theorem validIpv4Octet_of_inv {curRev : List UInt8} {cur : Int}
    (hInv : OctetPrefixInv curRev cur) (hNonNeg : 0 ≤ cur) :
    validIpv4Octet curRev.reverse = true ∧ cur.toNat = decFoldNat curRev.reverse 0 := by
  rcases hInv with ⟨rfl, rfl⟩ | ⟨hNe, hDig, hNoZero, h0, h255, hVal⟩
  · omega
  · have hRevNe : curRev.reverse ≠ [] := by simp [hNe]
    have hLen1 : 1 ≤ curRev.reverse.length := by
      cases h : curRev.reverse with
      | nil => contradiction
      | cons _ _ => simp
    have hValNat : decFoldNat curRev.reverse 0 = cur.toNat := by omega
    have hLe255 : decFoldNat curRev.reverse 0 ≤ 255 := by omega
    by_cases hSingle0 : curRev.reverse = [48]
    · simp only [hSingle0, validIpv4Octet, decFoldNat, beq_self_eq_true, Bool.true_or,
        true_and] at hValNat ⊢
      exact hValNat.symm
    · have hLenBound : curRev.reverse.length ≤ 3 := by
        cases Decidable.em (curRev.reverse.length ≤ 3) with
        | inl h => exact h
        | inr hGt3 =>
            exfalso
            have hGe4 : curRev.reverse.length ≥ 4 := by omega
            have hFirstNe : curRev.reverse.getD 0 0 ≠ 48 := hNoZero (by omega)
            cases hLst : curRev.reverse with
            | nil => contradiction
            | cons x xs =>
                rw [hLst] at hDig hFirstNe hGe4 hLe255
                simp only [List.all_cons, Bool.and_eq_true] at hDig
                simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hFirstNe
                have hxGe49 : x.toNat ≥ 49 := by
                  have hxD := hDig.1
                  simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hxD
                  have : x.toNat ≠ 48 := fun h => hFirstNe (uint8_eq_of_toNat h)
                  omega
                have hMin : ∀ (ys : List UInt8) (a : Nat),
                    ys.all isAsciiDigit = true → a * 10 ^ ys.length ≤ decFoldNat ys a := by
                  intro ys
                  induction ys with
                  | nil => intro a _; simp [decFoldNat]
                  | cons y ys' ih =>
                      intro a hy
                      simp only [List.all_cons, Bool.and_eq_true] at hy
                      have hR := ih (a * 10 + (y.toNat - 48)) hy.2
                      simp only [decFoldNat, List.foldl_cons, List.length_cons, Nat.pow_succ] at hR ⊢
                      have h1 : a * (10 ^ ys'.length * 10) = a * 10 * 10 ^ ys'.length := by
                        rw [Nat.mul_assoc, Nat.mul_comm (10 ^ ys'.length) 10, ← Nat.mul_assoc]
                      have h2 : a * 10 * 10 ^ ys'.length ≤ (a * 10 + (y.toNat - 48)) * 10 ^ ys'.length :=
                        Nat.mul_le_mul_right _ (by omega)
                      omega
                have hGe1000 : 1000 ≤ decFoldNat (x :: xs) 0 := by
                  have hM := hMin xs (x.toNat - 48) hDig.2
                  have hXsLen : xs.length ≥ 3 := by simp at hGe4; omega
                  have hPow : 10 ^ 3 ≤ 10 ^ xs.length := Nat.pow_le_pow_right (by omega) hXsLen
                  have hM2 : 1 * 10 ^ 3 ≤ (x.toNat - 48) * 10 ^ xs.length :=
                    Nat.mul_le_mul (by omega) hPow
                  have hFold : decFoldNat (x :: xs) 0 = decFoldNat xs (x.toNat - 48) := by
                    simp [decFoldNat]
                  have : (10 ^ 3 : Nat) = 1000 := by decide
                  omega
                omega
      have hFirstNe : curRev.reverse.getD 0 0 ≠ 48 := by
        intro h0Eq
        by_cases hLenEq1 : curRev.reverse.length = 1
        · cases hLst : curRev.reverse with
          | nil => contradiction
          | cons x xs =>
              rw [hLst] at hLenEq1 h0Eq
              simp at hLenEq1
              subst hLenEq1
              simp [List.getD] at h0Eq
              subst h0Eq
              exact hSingle0 hLst
        · exact hNoZero (by omega) h0Eq
      have hFirstBne : (curRev.reverse.getD 0 0 != 48) = true := by
        simp [bne_iff_ne]
        exact hFirstNe
      simp only [validIpv4Octet, hLen1, hLenBound, hFirstBne, hDig, hLe255, decide_true,
        Bool.and_self, Bool.or_true, true_and]
      exact hValNat.symm

theorem exists_false_of_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = false → ∃ x ∈ xs, p x = false
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with hx | hxs
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, hyp⟩ := exists_false_of_all_false p xs hxs
        exact ⟨y, by simp [hy], hyp⟩

theorem parseIpv4Loop_eq_build : ∀ (rest comps curRev : List UInt8) (compCount : Nat) (cur : Int),
    comps.length = compCount →
    OctetPrefixInv curRev cur →
    parseIpv4Loop rest comps compCount cur = buildIpv4FromRem comps (splitOnByteGo rest 46 curRev)
  | [], comps, curRev, compCount, cur, hCompsLen, hInv => by
      simp only [parseIpv4Loop, splitOnByteGo, buildIpv4FromRem]
      by_cases hFail : cur < 0 ∨ compCount != 3
      · have hCond : (cur < 0 || compCount != 3) = true := by
          rcases hFail with h | h <;> simp [h]
        simp only [hCond, ↓reduceIte]
        rcases hFail with hNeg | hNe3
        · rcases hInv with ⟨rfl, rfl⟩ | ⟨_, _, _, h0, _, _⟩
          · simp [validIpv4Octet]
          · omega
        · have hLenNe : (comps.length + ([curRev.reverse] : List (List UInt8)).length == 4) = false := by
            simp only [List.length_singleton, hCompsLen]
            have hNe : compCount ≠ 3 := by
              intro hEq; subst hEq; simp at hNe3
            exact beq_false_of_ne (by omega)
          simp only [hLenNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have hNonNeg : 0 ≤ cur := by
          cases Decidable.em (cur < 0) with
          | inl h => exfalso; exact hFail (Or.inl h)
          | inr h => omega
        have hComp3 : compCount = 3 := by
          cases Decidable.em (compCount = 3) with
          | inl h => exact h
          | inr h => exfalso; exact hFail (Or.inr (by simp [h]))
        have hCond : (cur < 0 || compCount != 3) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
          exact ⟨by omega, hComp3⟩
        simp only [hCond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hOctOk, hDecEq⟩ := validIpv4Octet_of_inv hInv hNonNeg
        have hLenEq : (comps.length + ([curRev.reverse] : List (List UInt8)).length == 4) = true := by
          simp [hCompsLen, hComp3]
        simp only [hLenEq, List.all_cons, List.all_nil, Bool.and_true, hOctOk,
          ↓reduceIte, List.map_cons, List.map_nil, hDecEq, List.append_assoc]
  | b :: tail, comps, curRev, compCount, cur, hCompsLen, hInv => by
      simp only [parseIpv4Loop, splitOnByteGo]
      by_cases hDot : b == 46
      · simp only [hDot, ↓reduceIte]
        by_cases hBad : cur < 0 ∨ compCount ≥ 4
        · have hCond : (cur < 0 || compCount ≥ 4) = true := by
            rcases hBad with h | h <;> simp [h]
          simp only [hCond, ↓reduceIte]
          rcases hBad with hNeg | hGe4
          · rcases hInv with ⟨rfl, rfl⟩ | ⟨_, _, _, h0, _, _⟩
            · have hV : validIpv4Octet ([] : List UInt8) = false := by decide
              simp [buildIpv4FromRem, hV]
            · omega
          · have hTailPos : (splitOnByteGo tail 46 []).length ≥ 1 := by
              obtain ⟨_, _, hEq, _⟩ := splitOnByteGo_head_shape tail [] 46
              rw [hEq]; simp
            have hLenNe : (comps.length + (curRev.reverse :: splitOnByteGo tail 46 []).length == 4) = false := by
              simp only [List.length_cons, hCompsLen]
              exact beq_false_of_ne (by omega)
            simp only [buildIpv4FromRem, hLenNe, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · have hNonNeg : 0 ≤ cur := by
            cases Decidable.em (cur < 0) with
            | inl h => exfalso; exact hBad (Or.inl h)
            | inr h => omega
          have hLt4 : compCount < 4 := by
            cases Decidable.em (compCount ≥ 4) with
            | inl h => exfalso; exact hBad (Or.inr h)
            | inr h => omega
          have hCond : (cur < 0 || compCount ≥ 4) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
            exact ⟨by omega, by omega⟩
          simp only [hCond, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hOctOk, hDecEq⟩ := validIpv4Octet_of_inv hInv hNonNeg
          have hRec := parseIpv4Loop_eq_build tail (comps ++ [cur.toNat.toUInt8]) [] (compCount + 1) (-1)
            (by simp [hCompsLen]) (Or.inl ⟨rfl, rfl⟩)
          rw [hRec]
          simp only [buildIpv4FromRem, List.length_append, List.length_cons, List.length_nil,
            List.all_cons, hOctOk, Bool.true_and, List.map_cons, hDecEq]
          have hAssoc : (comps.length + 1 + (splitOnByteGo tail 46 []).length == 4) =
              (comps.length + ((splitOnByteGo tail 46 []).length + 1) == 4) := by
            congr 1; omega
          rw [hAssoc]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
      · have hDotF : (b == 46) = false := Bool.eq_false_iff.mpr hDot
        simp only [hDotF, Bool.false_eq_true, ↓reduceIte]
        by_cases hDig : isAsciiDigit b = true
        · simp only [hDig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hCur0 : cur == 0
          · simp only [hCur0, ↓reduceIte]
            have hCurEq0 : cur = 0 := by simpa using hCur0
            rcases hInv with ⟨rfl, rfl⟩ | ⟨hNe, hDigPrev, hNoZero, _, _, hVal⟩
            · simp at hCurEq0
            · have hRev48 : curRev.reverse = [48] := by
                rw [hCurEq0] at hVal
                cases hLst : curRev.reverse with
                | nil => exfalso; apply hNe; simpa using hLst
                | cons x xs =>
                    rw [hLst] at hDigPrev
                    simp only [List.all_cons, Bool.and_eq_true, isAsciiDigit,
                      decide_eq_true_eq] at hDigPrev
                    cases xs with
                    | nil =>
                        simp [hLst, decFoldNat] at hVal
                        have hx48 : x = 48 := uint8_eq_of_toNat (by
                          have := hDigPrev.1.1
                          have h48 : x.toNat = 48 := by omega
                          exact h48)
                        subst hx48; rfl
                    | cons y ys =>
                        exfalso
                        have hGe2 : curRev.reverse.length ≥ 2 := by simp [hLst]
                        have hNe48 := hNoZero hGe2
                        simp only [hLst, List.getD, List.getElem?_cons_zero,
                          Option.getD_some] at hNe48
                        have hx49 : x.toNat ≥ 49 := by
                          have : x.toNat ≠ 48 := fun h => hNe48 (uint8_eq_of_toNat h)
                          have := hDigPrev.1.1
                          omega
                        have hRestDig := hDigPrev.2
                        simp only [List.all_cons, Bool.and_eq_true, isAsciiDigit,
                          decide_eq_true_eq] at hRestDig
                        have hyDig : y.toNat ≥ 48 := hRestDig.1.1
                        have hYsDig : ys.all isAsciiDigit = true := by
                          simpa [isAsciiDigit] using hRestDig.2
                        have hGeAcc := decFoldNat_ge_acc ys ((x.toNat - 48) * 10 + (y.toNat - 48)) hYsDig
                        have hFold : decFoldNat (x :: y :: ys) 0 =
                            decFoldNat ys ((x.toNat - 48) * 10 + (y.toNat - 48)) := by
                          simp [decFoldNat]
                        rw [hLst] at hVal
                        omega
              obtain ⟨sfx, ts, hSplitEq, _⟩ := splitOnByteGo_head_shape tail (b :: curRev) 46
              rw [hSplitEq]
              have hHeadBad : validIpv4Octet (curRev.reverse ++ b :: sfx) = false := by
                apply validIpv4Octet_false_of_leading_zero
                · simp [hRev48]
                · simp [hRev48, List.getD]
              simp [buildIpv4FromRem, List.reverse_cons, List.append_assoc, hHeadBad]
          · simp only [hCur0, Bool.false_eq_true, ↓reduceIte]
            let baseCur : Int := if cur < 0 then 0 else cur
            let nextCur : Int := baseCur * 10 + ((b.toNat : Int) - 48)
            have hDigBound : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
              simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at hDig; exact hDig
            by_cases hGt255 : nextCur > 255
            · have hGtIf : decide ((if cur < 0 then (0 : Int) else cur) * 10 + ((b.toNat : Int) - 48) > 255) = true :=
                decide_eq_true hGt255
              have hIfEq : (if nextCur > 255 then (none : Option AddressKey) else
                  parseIpv4Loop tail comps compCount nextCur) = none := by
                simp [hGt255]
              change (if nextCur > 255 then (none : Option AddressKey) else
                  parseIpv4Loop tail comps compCount nextCur) = _
              rw [hIfEq]
              obtain ⟨sfx, ts, hSplitEq, _⟩ := splitOnByteGo_head_shape tail (b :: curRev) 46
              rw [hSplitEq]
              have hHeadBad : validIpv4Octet (curRev.reverse ++ b :: sfx) = false := by
                by_cases hSfxDig : sfx.all isAsciiDigit = true
                · apply validIpv4Octet_false_of_gt_255
                  have hBaseEq : (decFoldNat curRev.reverse 0 : Int) = baseCur := by
                    rcases hInv with ⟨rfl, rfl⟩ | ⟨_, _, _, h0, _, hVal⟩
                    · simp [baseCur, decFoldNat]
                    · have hNneg : ¬ cur < 0 := by omega
                      have hBaseIf : (if cur < 0 then (0 : Int) else cur) = cur := by simp [hNneg]
                      simp only [baseCur, hBaseIf, hVal]
                  have hStep : decFoldNat (curRev.reverse ++ [b]) 0 = nextCur.toNat := by
                    rw [decFoldNat_append]
                    simp only [decFoldNat, List.foldl_cons, List.foldl_nil] at hBaseEq ⊢
                    omega
                  have hGe := decFoldNat_ge_acc sfx (nextCur.toNat) hSfxDig
                  rw [← hStep] at hGe
                  have h1 : decFoldNat (curRev.reverse ++ b :: sfx) 0 =
                      decFoldNat sfx (decFoldNat (curRev.reverse ++ [b]) 0) := by
                    rw [← decFoldNat_append, List.append_assoc]; rfl
                  omega
                · have hNotAll : ∃ x ∈ sfx, isAsciiDigit x = false :=
                    exists_false_of_all_false isAsciiDigit sfx (Bool.eq_false_iff.mpr hSfxDig)
                  obtain ⟨x, hxMem, hxBad⟩ := hNotAll
                  exact validIpv4Octet_false_of_non_digit (List.mem_append_right _ (by simp [hxMem])) hxBad
              simp [buildIpv4FromRem, List.reverse_cons, List.append_assoc, hHeadBad]
            · have hIfEq : (if nextCur > 255 then (none : Option AddressKey) else
                  parseIpv4Loop tail comps compCount nextCur) =
                  parseIpv4Loop tail comps compCount nextCur := by
                simp [hGt255]
              change (if nextCur > 255 then (none : Option AddressKey) else
                  parseIpv4Loop tail comps compCount nextCur) = _
              rw [hIfEq]
              have hNextInv : OctetPrefixInv (b :: curRev) nextCur := by
                right
                have hRevNe : b :: curRev ≠ [] := by simp
                rcases hInv with ⟨rfl, rfl⟩ | ⟨hNe, hDigPrev, hNoZero, h0, h255, hVal⟩
                · refine ⟨hRevNe, by simp [hDig], fun h => by simp at h, by omega, by omega, ?_⟩
                  simp only [nextCur, baseCur, List.reverse_cons, List.reverse_nil, List.nil_append,
                    decFoldNat, List.foldl_cons, List.foldl_nil]
                  omega
                · have hNneg : ¬ cur < 0 := by omega
                  have hCurNe0 : cur ≠ 0 := by intro h0'; subst h0'; simp at hCur0
                  have hFirstNe : (b :: curRev).reverse.length ≥ 2 → (b :: curRev).reverse.getD 0 0 ≠ 48 := by
                    intro _
                    cases hL : curRev.reverse with
                    | nil => exfalso; apply hNe; simpa using hL
                    | cons x xs =>
                        cases xs with
                        | nil =>
                            intro h48
                            simp [hL, List.reverse_cons, List.getD] at h48
                            subst h48
                            simp [hL, decFoldNat] at hVal
                            omega
                        | cons y ys =>
                            have := hNoZero (by simp [hL])
                            simpa [hL, List.reverse_cons, List.getD] using this
                  refine ⟨hRevNe, ?_, hFirstNe, by omega, by omega, ?_⟩
                  · simp [List.reverse_cons, hDigPrev, hDig]
                  · rw [List.reverse_cons, decFoldNat_append]
                    have hBaseIf : (if cur < 0 then (0 : Int) else cur) = cur := by simp [hNneg]
                    simp only [decFoldNat, List.foldl_cons, List.foldl_nil, nextCur, baseCur, hBaseIf]
                    simp only [decFoldNat] at hVal
                    omega
              exact parseIpv4Loop_eq_build tail comps (b :: curRev) compCount nextCur hCompsLen hNextInv
        · have hDigF : isAsciiDigit b = false := Bool.eq_false_iff.mpr hDig
          simp only [hDigF, Bool.not_false, ↓reduceIte]
          obtain ⟨sfx, ts, hSplitEq, _⟩ := splitOnByteGo_head_shape tail (b :: curRev) 46
          rw [hSplitEq]
          have hHeadBad : validIpv4Octet (curRev.reverse ++ b :: sfx) = false :=
            validIpv4Octet_false_of_non_digit (List.mem_append_right _ (by simp)) hDigF
          simp [buildIpv4FromRem, List.reverse_cons, List.append_assoc, hHeadBad]

theorem parseTheIpv4TextIntoTheKey_eq_spec (bs : List UInt8) :
    parseTheIpv4TextIntoTheKey bs = parseIpv4Spec bs := by
  have h := parseIpv4Loop_eq_build bs [] [] 0 (-1) rfl (Or.inl ⟨rfl, rfl⟩)
  rw [parseTheIpv4TextIntoTheKey, h]
  simp only [buildIpv4FromRem, parseIpv4Spec, splitOnByte]
  cases hSplit : splitOnByteGo bs 46 [] with
  | nil => simp
  | cons o0 r0 =>
      cases r0 with
      | nil => simp
      | cons o1 r1 =>
          cases r1 with
          | nil => simp
          | cons o2 r2 =>
              cases r2 with
              | nil => simp
              | cons o3 r3 =>
                  cases r3 with
                  | nil =>
                      simp only [List.length_nil, Nat.zero_add, List.length_cons, beq_self_eq_true,
                        Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.nil_append,
                        List.map_cons, List.map_nil]
                      by_cases hV : (validIpv4Octet o0 && validIpv4Octet o1 && validIpv4Octet o2 && validIpv4Octet o3) = true
                      · have hV' : (validIpv4Octet o0 && (validIpv4Octet o1 && (validIpv4Octet o2 && validIpv4Octet o3))) = true := by
                          simpa [Bool.and_assoc] using hV
                        simp [hV, hV']
                      · have hVF : (validIpv4Octet o0 && validIpv4Octet o1 && validIpv4Octet o2 && validIpv4Octet o3) = false :=
                          Bool.eq_false_iff.mpr hV
                        have hVF' : (validIpv4Octet o0 && (validIpv4Octet o1 && (validIpv4Octet o2 && validIpv4Octet o3))) = false := by
                          simpa [Bool.and_assoc] using hVF
                        simp [hVF, hVF']
                  | cons o4 r4 =>
                      simp

theorem parseTheIpv4TextIntoTheKey_props {bs : List UInt8} {k : AddressKey}
    (h : parseTheIpv4TextIntoTheKey bs = some k) :
    k.kind = .ipv4 ∧ k.bytes.length = 16 ∧ k.bytes.drop 4 = List.replicate 12 0 := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec] at h
  simp only [parseIpv4Spec] at h
  split at h
  · split at h
    · cases h
      simp
    · cases h
  · cases h

theorem splitOnByteGo_len_add (rest curRev : List UInt8) (sep : UInt8) :
    rest.length + curRev.length + 1 =
      (splitOnByteGo rest sep curRev).foldl (fun a x => a + x.length + 1) 0 := by
  induction rest generalizing curRev with
  | nil =>
      simp [splitOnByteGo, List.length_reverse]
  | cons b tail ih =>
      simp only [splitOnByteGo]
      split
      · have ih0 := ih []
        simp only [List.length_nil, Nat.add_zero] at ih0
        simp only [List.foldl_cons, List.length_reverse]
        have hShift : ∀ (xs : List (List UInt8)) (acc : Nat),
            xs.foldl (fun a x => a + x.length + 1) acc =
              acc + xs.foldl (fun a x => a + x.length + 1) 0 := by
          intro xs
          induction xs with
          | nil => intro acc; simp
          | cons y ys ihy =>
              intro acc
              simp only [List.foldl_cons]
              rw [ihy (acc + y.length + 1), ihy (0 + y.length + 1)]
              omega
        rw [hShift, ← ih0]
        simp only [List.length_cons]
        omega
      · have ihB := ih (b :: curRev)
        simp only [List.length_cons] at ihB
        rw [← ihB]
        simp only [List.length_cons]
        omega

theorem validIpv4Octet_len_le_3 {bs : List UInt8} (h : validIpv4Octet bs = true) :
    bs.length ≤ 3 := by
  simp only [validIpv4Octet, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨⟨_, hLen⟩, _⟩, _⟩, _⟩
  · decide
  · exact hLen

theorem parseTheIpv4TextIntoTheKey_len_bound {bs : List UInt8} {k : AddressKey}
    (h : parseTheIpv4TextIntoTheKey bs = some k) : bs.length ≤ 15 := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec] at h
  simp only [parseIpv4Spec] at h
  split at h
  · rename_i o0 o1 o2 o3 hSplit
    split at h
    · rename_i hOcts
      simp only [Bool.and_eq_true] at hOcts
      have h0 := validIpv4Octet_len_le_3 hOcts.1.1.1
      have h1 := validIpv4Octet_len_le_3 hOcts.1.1.2
      have h2 := validIpv4Octet_len_le_3 hOcts.1.2
      have h3 := validIpv4Octet_len_le_3 hOcts.2
      have hSum := splitOnByteGo_len_add bs [] 46
      change bs.length + 0 + 1 = (splitOnByte bs 46).foldl (fun a x => a + x.length + 1) 0 at hSum
      rw [hSplit] at hSum
      simp only [List.foldl_cons, List.foldl_nil] at hSum
      omega
    · cases h
  · cases h

theorem parseTheIpv4TextIntoTheKey_rejects_leading_zero {bs : List UInt8}
    (hZero : ∃ o ∈ splitOnByte bs 46, o.length ≥ 2 ∧ o.getD 0 0 = 48) :
    parseTheIpv4TextIntoTheKey bs = none := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec]
  obtain ⟨o, hoMem, hoLen, hoFirst⟩ := hZero
  have hoBad := validIpv4Octet_false_of_leading_zero hoLen hoFirst
  simp only [parseIpv4Spec]
  split
  · rename_i o0 o1 o2 o3 hSplit
    rw [hSplit] at hoMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoMem
    rcases hoMem with rfl | rfl | rfl | rfl <;> simp [hoBad]
  · rfl

theorem validIpv4Octet_dec_injective : ∀ {o1 o2 : List UInt8},
    validIpv4Octet o1 = true → validIpv4Octet o2 = true →
    (decFoldNat o1 0).toUInt8 = (decFoldNat o2 0).toUInt8 →
    o1 = o2 := by
  intro o1 o2 hv1 hv2 hEq
  have hMod : ∀ {o : List UInt8}, validIpv4Octet o = true → decFoldNat o 0 ≤ 255 := by
    intro o hv
    simp only [validIpv4Octet, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    rcases hv with rfl | h
    · decide
    · exact h.2
  have hVal1 := hMod hv1
  have hVal2 := hMod hv2
  have hNatEq : decFoldNat o1 0 = decFoldNat o2 0 := by
    have hTo := congrArg UInt8.toNat hEq
    simp only [UInt8.toNat_ofNat'] at hTo
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hTo
    exact hTo
  -- Prove injectivity by enumerating valid lengths 1..3 cleanly via a canonical digit decomposition.
  have hDecomp : ∀ {o : List UInt8}, validIpv4Octet o = true →
      (o.length = 1 ∧ ∃ d0 : UInt8, o = [d0] ∧ isAsciiDigit d0 = true ∧ decFoldNat o 0 = d0.toNat - 48) ∨
      (o.length = 2 ∧ ∃ d0 d1 : UInt8, o = [d0, d1] ∧ isAsciiDigit d0 = true ∧ isAsciiDigit d1 = true ∧
        d0 ≠ 48 ∧ decFoldNat o 0 = (d0.toNat - 48) * 10 + (d1.toNat - 48)) ∨
      (o.length = 3 ∧ ∃ d0 d1 d2 : UInt8, o = [d0, d1, d2] ∧ isAsciiDigit d0 = true ∧
        isAsciiDigit d1 = true ∧ isAsciiDigit d2 = true ∧ d0 ≠ 48 ∧
        decFoldNat o 0 = (d0.toNat - 48) * 100 + (d1.toNat - 48) * 10 + (d2.toNat - 48)) := by
    intro o hv
    have hLen := validIpv4Octet_len_le_3 hv
    simp only [validIpv4Octet, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne] at hv
    rcases hv with rfl | ⟨⟨⟨⟨h1, _⟩, hNe48⟩, hAll⟩, _⟩
    · left; refine ⟨rfl, 48, rfl, by decide, by decide⟩
    · cases o with
      | nil => simp at h1
      | cons a rest =>
          cases rest with
          | nil =>
              simp only [List.all_cons, List.all_nil, Bool.and_true] at hAll
              left; exact ⟨rfl, a, rfl, hAll, by simp [decFoldNat]⟩
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hAll
                  right; left
                  refine ⟨rfl, a, b, rfl, hAll.1, hAll.2, by simpa [List.getD] using hNe48, ?_⟩
                  simp [decFoldNat]
              | cons c rest3 =>
                  cases rest3 with
                  | nil =>
                      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hAll
                      right; right
                      refine ⟨rfl, a, b, c, rfl, hAll.1, hAll.2.1, hAll.2.2,
                        by simpa [List.getD] using hNe48, ?_⟩
                      simp [decFoldNat]; omega
                  | cons d rest4 =>
                      simp at hLen
  rcases hDecomp hv1 with ⟨_, a0, rfl, ha0, hA⟩ | ⟨_, a0, a1, rfl, ha0, ha1, haNe, hA⟩ |
    ⟨_, a0, a1, a2, rfl, ha0, ha1, ha2, haNe, hA⟩ <;>
  rcases hDecomp hv2 with ⟨_, b0, rfl, hb0, hB⟩ | ⟨_, b0, b1, rfl, hb0, hb1, hbNe, hB⟩ |
    ⟨_, b0, b1, b2, rfl, hb0, hb1, hb2, hbNe, hB⟩
  all_goals
    simp only [isAsciiDigit, Bool.and_eq_true, decide_eq_true_eq] at *
    try (have : a0.toNat ≠ 48 := fun h => haNe (uint8_eq_of_toNat h))
    try (have : b0.toNat ≠ 48 := fun h => hbNe (uint8_eq_of_toNat h))
    have hNatEq' : decFoldNat _ 0 = decFoldNat _ 0 := hNatEq
    rw [hA, hB] at hNatEq'
    try (exfalso; omega)
  · have : a0 = b0 := uint8_eq_of_toNat (by omega); subst this; rfl
  · have : a0 = b0 := uint8_eq_of_toNat (by omega)
    have : a1 = b1 := uint8_eq_of_toNat (by omega)
    subst_vars; rfl
  · have : a0 = b0 := uint8_eq_of_toNat (by omega)
    have : a1 = b1 := uint8_eq_of_toNat (by omega)
    have : a2 = b2 := uint8_eq_of_toNat (by omega)
    subst_vars; rfl

theorem splitOnByteGo_injective (sep : UInt8) : ∀ (a b curRev : List UInt8),
    splitOnByteGo a sep curRev = splitOnByteGo b sep curRev → a = b := by
  intro a
  induction a with
  | nil =>
      intro b curRev h
      cases b with
      | nil => rfl
      | cons y ys =>
          exfalso
          simp only [splitOnByteGo] at h
          by_cases hy : y == sep
          · simp only [hy, ↓reduceIte] at h
            obtain ⟨_, _, hEq, _⟩ := splitOnByteGo_head_shape ys [] sep
            have hLen := congrArg List.length h
            rw [hEq] at hLen
            simp at hLen
          · have hyF : (y == sep) = false := Bool.eq_false_iff.mpr hy
            simp only [hyF, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape ys (y :: curRev) sep
            rw [hEq] at h
            simp only [List.cons.injEq, List.reverse_cons, List.append_assoc] at h
            have hLen := congrArg List.length h.1
            simp at hLen
  | cons x xs ih =>
      intro b curRev h
      cases b with
      | nil =>
          exfalso
          simp only [splitOnByteGo] at h
          by_cases hx : x == sep
          · simp only [hx, ↓reduceIte] at h
            obtain ⟨_, _, hEq, _⟩ := splitOnByteGo_head_shape xs [] sep
            have hLen := congrArg List.length h
            rw [hEq] at hLen
            simp at hLen
          · have hxF : (x == sep) = false := Bool.eq_false_iff.mpr hx
            simp only [hxF, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (x :: curRev) sep
            rw [hEq] at h
            simp only [List.cons.injEq, List.reverse_cons, List.append_assoc] at h
            have hLen := congrArg List.length h.1
            simp at hLen
      | cons y ys =>
          simp only [splitOnByteGo] at h
          by_cases hx : x == sep <;> by_cases hy : y == sep
          · simp only [hx, hy, ↓reduceIte, List.cons.injEq] at h
            have hxy : x = y := by
              have hx' : x = sep := by simpa using hx
              have hy' : y = sep := by simpa using hy
              rw [hx', hy']
            rw [hxy, ih ys [] h.2]
          · exfalso
            have hyF : (y == sep) = false := Bool.eq_false_iff.mpr hy
            simp only [hx, hyF, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape ys (y :: curRev) sep
            rw [hEq] at h
            simp only [List.cons.injEq, List.reverse_cons, List.append_assoc] at h
            have hLen := congrArg List.length h.1
            simp at hLen
          · exfalso
            have hxF : (x == sep) = false := Bool.eq_false_iff.mpr hx
            simp only [hxF, hy, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (x :: curRev) sep
            rw [hEq] at h
            simp only [List.cons.injEq, List.reverse_cons, List.append_assoc] at h
            have hLen := congrArg List.length h.1
            simp at hLen
          · have hxF : (x == sep) = false := Bool.eq_false_iff.mpr hx
            have hyF : (y == sep) = false := Bool.eq_false_iff.mpr hy
            simp only [hxF, hyF, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨sfx1, _, hEq1, _⟩ := splitOnByteGo_head_shape xs (x :: curRev) sep
            obtain ⟨sfx2, _, hEq2, _⟩ := splitOnByteGo_head_shape ys (y :: curRev) sep
            have h12 := hEq1.symm.trans (h.trans hEq2)
            simp only [List.cons.injEq, List.reverse_cons, List.append_assoc] at h12
            have hApp := List.append_cancel_left h12.1
            have hxy : x = y := ((List.cons.injEq _ _ _ _).mp hApp).1
            subst hxy
            exact congrArg (x :: ·) (ih ys (x :: curRev) h)

theorem parseTheIpv4TextIntoTheKey_injective {a b : List UInt8} {ka kb : AddressKey}
    (ha : parseTheIpv4TextIntoTheKey a = some ka)
    (hb : parseTheIpv4TextIntoTheKey b = some kb)
    (hEq : addressKeyEq ka kb = true) :
    a = b := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec] at ha hb
  simp only [parseIpv4Spec] at ha hb
  cases haS : splitOnByte a 46 with
  | nil => simp [haS] at ha
  | cons a0 ar0 =>
      cases ar0 with
      | nil => simp [haS] at ha
      | cons a1 ar1 =>
          cases ar1 with
          | nil => simp [haS] at ha
          | cons a2 ar2 =>
              cases ar2 with
              | nil => simp [haS] at ha
              | cons a3 ar3 =>
                  cases ar3 with
                  | cons _ _ => simp [haS] at ha
                  | nil =>
                      cases hbS : splitOnByte b 46 with
                      | nil => simp [hbS] at hb
                      | cons b0 br0 =>
                          cases br0 with
                          | nil => simp [hbS] at hb
                          | cons b1 br1 =>
                              cases br1 with
                              | nil => simp [hbS] at hb
                              | cons b2 br2 =>
                                  cases br2 with
                                  | nil => simp [hbS] at hb
                                  | cons b3 br3 =>
                                      cases br3 with
                                      | cons _ _ => simp [hbS] at hb
                                      | nil =>
                                          simp only [haS] at ha
                                          simp only [hbS] at hb
                                          split at ha
                                          · rename_i haO
                                            split at hb
                                            · rename_i hbO
                                              cases ha; cases hb
                                              simp [addressKeyEq, AddressKind.byteCount] at hEq
                                              simp only [Bool.and_eq_true] at haO hbO
                                              have h0 := validIpv4Octet_dec_injective haO.1.1.1 hbO.1.1.1 hEq.1
                                              have h1 := validIpv4Octet_dec_injective haO.1.1.2 hbO.1.1.2 hEq.2.1
                                              have h2 := validIpv4Octet_dec_injective haO.1.2 hbO.1.2 hEq.2.2.1
                                              have h3 := validIpv4Octet_dec_injective haO.2 hbO.2 hEq.2.2.2
                                              subst h0 h1 h2 h3
                                              exact splitOnByteGo_injective 46 a b [] (haS.trans hbS.symm)
                                            · cases hb
                                          · cases ha

-- 3C. IPv6 Parsing Theorems

theorem encodeUInt16GroupsBE_length (gs : List UInt16) :
    (encodeUInt16GroupsBE gs).length = gs.length * 2 := by
  induction gs with
  | nil => simp [encodeUInt16GroupsBE]
  | cons g gs ih => simp [encodeUInt16GroupsBE, ih]; omega

theorem finishIpv6Key_props {headVals tailVals : List UInt16} {compIdx : Int} {k : AddressKey}
    (h : finishIpv6Key headVals tailVals compIdx = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  simp only [finishIpv6Key] at h
  by_cases hc : compIdx ≥ 0
  · simp only [hc, ↓reduceIte] at h
    by_cases hLe : headVals.length + tailVals.length ≤ 7
    · simp only [hLe, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      simp [encodeUInt16GroupsBE_length]
      omega
    · simp only [hLe, ↓reduceIte] at h
      cases h
  · simp only [hc, ↓reduceIte] at h
    by_cases hEq : headVals.length + tailVals.length = 8
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      simp [encodeUInt16GroupsBE_length]
      omega
    · simp only [hEq, ↓reduceIte] at h
      cases h

theorem parseIpv6Loop_props (bs : List UInt8) (cursor : Nat) (headVals tailVals : List UInt16)
    (compIdx : Int) (k : AddressKey)
    (h : parseIpv6Loop bs cursor headVals tailVals compIdx = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  rw [parseIpv6Loop] at h
  by_cases hOut : cursor ≥ bs.length
  · simp only [hOut, ↓reduceDIte] at h
    exact finishIpv6Key_props h
  · simp only [hOut, ↓reduceDIte] at h
    split at h
    · split at h
      · cases h
      · split at h
        · exact finishIpv6Key_props h
        · exact parseIpv6Loop_props bs (cursor + 1) headVals tailVals (headVals.length : Int) k h
    · cases hDelim : firstColonOrDotOffset (bs.drop cursor) with
      | some p =>
          cases p with
          | mk delOff isDot =>
              cases isDot
              · simp only [hDelim] at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · cases hHex : c3ToUShortHex ((bs.drop cursor).take delOff) with
                    | none => simp [hHex] at h
                    | some gVal =>
                        simp only [hHex] at h
                        split at h
                        · cases h
                        · split at h
                          · split at h
                            · cases h
                            · exact parseIpv6Loop_props bs (cursor + delOff + 1) headVals (tailVals ++ [gVal]) compIdx k h
                          · split at h
                            · cases h
                            · exact parseIpv6Loop_props bs (cursor + delOff + 1) (headVals ++ [gVal]) tailVals compIdx k h
              · simp only [hDelim] at h
                cases hV4 : parseTheIpv4TextIntoTheKey (bs.drop cursor) with
                | none => simp [hV4] at h
                | some tailKey =>
                    simp only [hV4] at h
                    by_cases hMax : headVals.length + tailVals.length > (if compIdx ≥ 0 then 5 else 6)
                    · simp [hMax] at h
                    · simp only [hMax, ↓reduceIte] at h
                      exact finishIpv6Key_props h
      | none =>
          simp only [hDelim] at h
          split at h
          · cases h
          · split at h
            · cases h
            · cases hHex : c3ToUShortHex (bs.drop cursor) with
              | none => simp [hHex] at h
              | some gVal =>
                  simp only [hHex] at h
                  split at h
                  · split at h
                    · cases h
                    · exact parseIpv6Loop_props bs bs.length headVals (tailVals ++ [gVal]) compIdx k h
                  · split at h
                    · cases h
                    · exact parseIpv6Loop_props bs bs.length (headVals ++ [gVal]) tailVals compIdx k h
termination_by bs.length - cursor
decreasing_by
  all_goals omega

theorem parseTheIpv6TextIntoTheKey_props {bs : List UInt8} {k : AddressKey}
    (h : parseTheIpv6TextIntoTheKey bs = some k) :
    k.kind = .ipv6 ∧ k.bytes.length = 16 := by
  cases bs with
  | nil => simp [parseTheIpv6TextIntoTheKey] at h
  | cons b0 rest =>
      simp only [parseTheIpv6TextIntoTheKey] at h
      split at h
      · cases rest with
        | nil => simp at h
        | cons b1 tail =>
            simp only at h
            split at h
            · simp at h
            · split at h
              · cases h; simp
              · exact parseIpv6Loop_props _ 2 [] [] 0 k h
      · exact parseIpv6Loop_props _ 0 [] [] (-1) k h

theorem joinColon_append_singleton (xs : List (List UInt8)) (x : List UInt8)
    (hNe : xs ≠ []) :
    joinColon (xs ++ [x]) = joinColon xs ++ [58] ++ x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
      cases ys with
      | nil => simp [joinColon]
      | cons z zs =>
          have ih' := ih (by simp)
          simp only [List.cons_append, joinColon] at ih' ⊢
          rw [ih', ← List.append_assoc, ← List.append_assoc]

theorem take_add_take_drop (bs : List UInt8) (cursor k : Nat) :
    bs.take (cursor + k) = bs.take cursor ++ (bs.drop cursor).take k := by
  induction bs generalizing cursor with
  | nil => simp
  | cons b rest ih =>
      cases cursor with
      | zero => simp
      | succ c =>
          simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
          exact congrArg (b :: ·) (ih c)

theorem firstColonOrDotOffset_byte : ∀ {xs : List UInt8} {idx : Nat} {isDot : Bool},
    firstColonOrDotOffset xs = some (idx, isDot) →
    xs.getD idx 0 = if isDot then 46 else 58
  | [], _, _, h => by simp [firstColonOrDotOffset] at h
  | b :: rest, idx, isDot, h => by
      simp only [firstColonOrDotOffset] at h
      split at h
      · rename_i hDot
        cases h; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, ↓reduceIte]
        exact beq_iff_eq.mp hDot
      · split at h
        · rename_i hCol
          cases h; simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Bool.false_eq_true,
            ↓reduceIte]
          exact beq_iff_eq.mp hCol
        · cases hRec : firstColonOrDotOffset rest with
          | none => simp [hRec] at h
          | some p =>
              simp [hRec] at h
              obtain ⟨rfl, rfl⟩ := h
              simpa [List.getD] using firstColonOrDotOffset_byte hRec

theorem take_succ_eq_take_append_getD {xs : List UInt8} {n : Nat} (hn : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs.getD n 0] := by
  induction xs generalizing n with
  | nil => simp at hn
  | cons y ys ih =>
      cases n with
      | zero => simp [List.getD]
      | succ k =>
          simp only [List.length_cons] at hn
          simp only [List.take_succ_cons, List.cons_append, List.getD, List.getElem?_cons_succ]
          exact congrArg (y :: ·) (ih (by omega))

def PrefixMatches (bs : List UInt8) (cursor : Nat) (headVals tailVals : List UInt16)
    (compIdx : Int) : Prop :=
  cursor ≤ bs.length ∧
  (compIdx < 0 → tailVals = []) ∧
  (compIdx < 0 → cursor = 0 → bs.getD 0 0 ≠ 58) ∧
  ∃ (headTexts tailTexts : List (List UInt8)),
    headTexts.length = headVals.length ∧
    (∀ i, i < headTexts.length → validHexGroup (headTexts.getD i []) (headVals.getD i 0)) ∧
    tailTexts.length = tailVals.length ∧
    (∀ i, i < tailTexts.length → validHexGroup (tailTexts.getD i []) (tailVals.getD i 0)) ∧
    (if compIdx < 0 then
      bs.take cursor =
        (if headTexts.isEmpty then []
         else joinColon headTexts ++ (if cursor < bs.length then [58] else [])) ∧
      (cursor = 0 ↔ headTexts.isEmpty = true)
    else
      bs.take cursor =
        joinColon headTexts ++ [58, 58] ++
          (if tailTexts.isEmpty then []
           else joinColon tailTexts ++ (if cursor < bs.length then [58] else [])))

theorem validHexGroup_append_inv {texts : List (List UInt8)} {vals : List UInt16}
    {t : List UInt8} {v : UInt16}
    (hLen : texts.length = vals.length)
    (hAll : ∀ i, i < texts.length → validHexGroup (texts.getD i []) (vals.getD i 0))
    (hNew : validHexGroup t v) :
    ∀ i, i < (texts ++ [t]).length → validHexGroup ((texts ++ [t]).getD i []) ((vals ++ [v]).getD i 0) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hLt : i < texts.length
  · have h1 : (texts ++ [t]).getD i [] = texts.getD i [] := by
      simp [List.getD, List.getElem?_append_left hLt]
    have h2 : (vals ++ [v]).getD i 0 = vals.getD i 0 := by
      simp [List.getD, List.getElem?_append_left (by omega : i < vals.length)]
    rw [h1, h2]
    exact hAll i hLt
  · have hiEq : i = texts.length := by omega
    subst hiEq
    have h1 : (texts ++ [t]).getD texts.length [] = t := by
      simp [List.getD]
    have h2 : (vals ++ [v]).getD texts.length 0 = v := by
      simp [List.getD, hLen]
    rw [h1, h2]
    exact hNew

theorem parseIpv6Loop_sound (bs : List UInt8) (cursor : Nat) (headVals tailVals : List UInt16)
    (compIdx : Int) (k : AddressKey)
    (hPref : PrefixMatches bs cursor headVals tailVals compIdx)
    (hParse : parseIpv6Loop bs cursor headVals tailVals compIdx = some k) :
    Ipv6TextSpec bs k := by
  rcases hPref with ⟨hCurLe, hNegTail, hNoLead, headTexts, tailTexts, hHLen, hHAll, hTLen, hTAll, hShape⟩
  rw [parseIpv6Loop] at hParse
  by_cases hOut : cursor ≥ bs.length
  · have hCurEq : cursor = bs.length := by omega
    subst hCurEq
    simp only [hOut, ↓reduceDIte, finishIpv6Key] at hParse
    by_cases hc : compIdx ≥ 0
    · simp only [hc, ↓reduceIte] at hParse
      by_cases hLe : headVals.length + tailVals.length ≤ 7
      · simp only [hLe, ↓reduceIte, Option.some.injEq] at hParse
        subst hParse
        have hNotNeg : ¬ compIdx < 0 := by omega
        simp only [hNotNeg, ↓reduceIte, Nat.lt_irrefl, List.take_length] at hShape
        refine ⟨rfl, by simp [encodeUInt16GroupsBE_length]; omega,
          headTexts, headVals, tailTexts, tailVals, none, true,
          hHLen, hHAll, hTLen, hTAll, trivial, ?_⟩
        simp only [List.append_nil, ↓reduceIte]
        refine ⟨⟨hLe, ?_⟩, by simp⟩
        cases hTE : tailTexts.isEmpty with
        | true =>
            have hTnil : tailTexts = [] := List.isEmpty_iff.mp hTE
            simp [hTnil, joinColon] at hShape ⊢
            exact hShape
        | false =>
            simp only [hTE, Bool.false_eq_true, ↓reduceIte] at hShape
            simpa [List.append_assoc] using hShape
      · simp only [hLe, ↓reduceIte] at hParse
        cases hParse
    · have hNeg : compIdx < 0 := by omega
      simp only [hc, ↓reduceIte] at hParse
      by_cases hEq : headVals.length + tailVals.length = 8
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hParse
        subst hParse
        have hTnil : tailVals = [] := hNegTail hNeg
        subst hTnil
        have hTTnil : tailTexts = [] := by
          cases tailTexts with
          | nil => rfl
          | cons _ _ => simp at hTLen
        subst hTTnil
        have hEq8 : headVals.length = 8 := by simp at hEq; exact hEq
        simp only [hNeg, ↓reduceIte, Nat.lt_irrefl, List.take_length] at hShape
        have hHNe : headTexts.isEmpty = false := by
          cases headTexts with
          | nil => simp at hHLen; omega
          | cons _ _ => rfl
        simp only [hHNe, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hShape
        refine ⟨rfl, by simp [encodeUInt16GroupsBE_length]; omega,
          headTexts, headVals, [], [], none, false,
          hHLen, hHAll, rfl, fun _ h => by simp at h, trivial, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil, Nat.add_zero]
        refine ⟨⟨hEq8, trivial, hShape.1⟩, by simp [hEq8]⟩
      · simp only [hEq, ↓reduceIte] at hParse
        cases hParse
  · have hCurLt : cursor < bs.length := Nat.lt_of_not_le hOut
    simp only [hOut, ↓reduceDIte] at hParse
    by_cases hCol : bs[cursor] == 58
    · simp only [hCol, ↓reduceIte] at hParse
      have hByte58 : bs.getD cursor 0 = 58 := by
        have hGet : bs.getD cursor 0 = bs[cursor] := by simp [List.getD, hCurLt]
        rw [hGet]; exact beq_iff_eq.mp hCol
      by_cases hc : compIdx ≥ 0
      · simp [hc] at hParse
      · have hNeg : compIdx < 0 := by omega
        have hTnil : tailVals = [] := hNegTail hNeg
        subst hTnil
        have hTTnil : tailTexts = [] := by
          cases tailTexts with
          | nil => rfl
          | cons _ _ => simp at hTLen
        subst hTTnil
        simp only [hc, ↓reduceIte] at hParse
        simp only [hNeg, ↓reduceIte, hCurLt] at hShape
        have hCurPos : cursor ≠ 0 := by
          intro h0; subst h0
          exact hNoLead hNeg rfl hByte58
        have hHNe : headTexts.isEmpty = false := by
          cases hHE : headTexts.isEmpty with
          | false => rfl
          | true => exfalso; exact hCurPos (hShape.2.mpr hHE)
        have hPrefCol : bs.take (cursor + 1) = joinColon headTexts ++ [58, 58] := by
          rw [take_succ_eq_take_append_getD hCurLt, hShape.1]
          simp only [hHNe, Bool.false_eq_true, ↓reduceIte, hByte58, List.append_assoc,
            List.cons_append, List.nil_append]
        by_cases hAtEnd : cursor + 1 == bs.length
        · have hEndEq : cursor + 1 = bs.length := beq_iff_eq.mp hAtEnd
          simp only [hAtEnd, ↓reduceIte, finishIpv6Key] at hParse
          have hCompGe : (headVals.length : Int) ≥ 0 := by omega
          simp only [hCompGe, ↓reduceIte] at hParse
          by_cases hLe7 : headVals.length + ([] : List UInt16).length ≤ 7
          · simp only [hLe7, ↓reduceIte, Option.some.injEq] at hParse
            subst hParse
            have hFull : bs = joinColon headTexts ++ [58, 58] := by
              rw [← List.take_length (l := bs), ← hEndEq, hPrefCol]
            refine ⟨rfl, by simp [encodeUInt16GroupsBE_length]; omega,
              headTexts, headVals, [], [], none, true,
              hHLen, hHAll, rfl, fun _ h => by simp at h, trivial, ?_⟩
            simp only [↓reduceIte, List.append_nil, joinColon]
            exact ⟨⟨by simpa using hLe7, by simpa using hFull⟩, by simp⟩
          · simp only [hLe7, ↓reduceIte] at hParse
            cases hParse
        · have hAtEndF : (cursor + 1 == bs.length) = false := Bool.eq_false_iff.mpr hAtEnd
          simp only [hAtEndF, Bool.false_eq_true, ↓reduceIte] at hParse
          have hNextCurLt : cursor + 1 ≤ bs.length := by omega
          have hNextPref : PrefixMatches bs (cursor + 1) headVals [] (headVals.length : Int) := by
            refine ⟨hNextCurLt, fun h => by omega, fun h => by omega,
              headTexts, [], hHLen, hHAll, rfl, fun _ h => by simp at h, ?_⟩
            have hNotNeg : ¬ (headVals.length : Int) < 0 := by omega
            simp only [hNotNeg, ↓reduceIte, List.isEmpty_nil, List.append_nil]
            exact hPrefCol
          exact parseIpv6Loop_sound bs (cursor + 1) headVals [] (headVals.length : Int) k hNextPref hParse
    · have hColF : (bs[cursor] == 58) = false := Bool.eq_false_iff.mpr hCol
      simp only [hColF, Bool.false_eq_true, ↓reduceIte] at hParse
      cases hDelim : firstColonOrDotOffset (bs.drop cursor) with
      | some p =>
          cases p with
          | mk delOff isDot =>
              cases isDot
              · simp only [hDelim] at hParse
                have hDelLt : delOff < (bs.drop cursor).length := firstColonOrDotOffset_lt hDelim
                have hDropLen : (bs.drop cursor).length = bs.length - cursor := List.length_drop
                have hGroupByte58 : (bs.drop cursor).getD delOff 0 = 58 := by
                  simpa using firstColonOrDotOffset_byte hDelim
                by_cases hLenBad : ((bs.drop cursor).take delOff).length == 0 ∨
                    ((bs.drop cursor).take delOff).length > 4
                · have hCond : (((bs.drop cursor).take delOff).length == 0 ||
                      decide (((bs.drop cursor).take delOff).length > 4)) = true := by
                    rcases hLenBad with h | h
                    · simp only [h, Bool.true_or]
                    · simp only [decide_eq_true h, Bool.or_true]
                  rw [hCond] at hParse; simp at hParse
                · have hGroupLen1 : 1 ≤ ((bs.drop cursor).take delOff).length := by
                    have hN0 : ¬ ((bs.drop cursor).take delOff).length == 0 := fun h => hLenBad (Or.inl h)
                    have hNe0 : ((bs.drop cursor).take delOff).length ≠ 0 := fun h => hN0 (beq_iff_eq.mpr h)
                    omega
                  have hGroupLen4 : ((bs.drop cursor).take delOff).length ≤ 4 := by
                    have hN4 : ¬ ((bs.drop cursor).take delOff).length > 4 := fun h => hLenBad (Or.inr h)
                    omega
                  have hCondF : (((bs.drop cursor).take delOff).length == 0 ||
                      decide (((bs.drop cursor).take delOff).length > 4)) = false := by
                    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
                      decide_eq_false_iff_not]
                    exact ⟨by omega, by omega⟩
                  simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hParse
                  by_cases hXdOk : (isAsciiXdigit (((bs.drop cursor).take delOff).getD 0 0) &&
                      isAsciiXdigit (((bs.drop cursor).take delOff).getD (((bs.drop cursor).take delOff).length - 1) 0)) = true
                  · have hXdBoth : isAsciiXdigit (((bs.drop cursor).take delOff).getD 0 0) = true ∧
                        isAsciiXdigit (((bs.drop cursor).take delOff).getD (((bs.drop cursor).take delOff).length - 1) 0) = true := by
                      simpa [Bool.and_eq_true] using hXdOk
                    simp only [hXdOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hParse
                    cases hHex : c3ToUShortHex ((bs.drop cursor).take delOff) with
                    | none => simp [hHex] at hParse
                    | some gVal =>
                        simp only [hHex] at hParse
                        have hValidGrp : validHexGroup ((bs.drop cursor).take delOff) gVal := by
                          obtain ⟨hAllXd, hValNat⟩ := (c3ToUShortHex_eq_strictHex hGroupLen1 hGroupLen4
                            hXdBoth.1 hXdBoth.2 gVal).mp hHex
                          exact ⟨hGroupLen1, hGroupLen4, hAllXd, hValNat⟩
                        by_cases hNextGe : cursor + delOff + 1 ≥ bs.length
                        · simp [hNextGe] at hParse
                        · simp only [hNextGe, ↓reduceIte] at hParse
                          have hNextLe : cursor + delOff + 1 ≤ bs.length := by omega
                          have hTakeStep : bs.take (cursor + delOff + 1) =
                              bs.take cursor ++ (bs.drop cursor).take delOff ++ [58] := by
                            have hLtFull : cursor + delOff < bs.length := by omega
                            rw [take_succ_eq_take_append_getD hLtFull, take_add_take_drop]
                            have hByteAt : bs.getD (cursor + delOff) 0 = 58 := by
                              simpa [List.getD, List.getElem?_drop] using hGroupByte58
                            rw [hByteAt, List.append_assoc]
                          have hNextLt : cursor + delOff + 1 < bs.length := by omega
                          by_cases hc : compIdx ≥ 0
                          · simp only [hc, ↓reduceIte] at hParse
                            by_cases hTail8 : tailVals.length ≥ 8
                            · simp [hTail8] at hParse
                            · simp only [hTail8, ↓reduceIte] at hParse
                              have hNotNeg : ¬ compIdx < 0 := by omega
                              simp only [hNotNeg, ↓reduceIte, hCurLt] at hShape
                              have hNextPref : PrefixMatches bs (cursor + delOff + 1) headVals (tailVals ++ [gVal]) compIdx := by
                                refine ⟨hNextLe, fun h => by omega, fun h => by omega,
                                  headTexts, tailTexts ++ [(bs.drop cursor).take delOff], hHLen, hHAll,
                                  by simp [hTLen], validHexGroup_append_inv hTLen hTAll hValidGrp, ?_⟩
                                simp only [hNotNeg, ↓reduceIte, hNextLt]
                                have hTNe : (tailTexts ++ [(bs.drop cursor).take delOff]).isEmpty = false := by simp
                                simp only [hTNe, Bool.false_eq_true, ↓reduceIte]
                                rw [hTakeStep, hShape]
                                cases hTE : tailTexts.isEmpty with
                                | true =>
                                    have hTnil : tailTexts = [] := List.isEmpty_iff.mp hTE
                                    simp [hTnil, joinColon, List.append_assoc]
                                | false =>
                                    have hTListNe : tailTexts ≠ [] := by
                                      intro hN; subst hN; simp at hTE
                                    simp only [Bool.false_eq_true, ↓reduceIte,
                                      joinColon_append_singleton tailTexts _ hTListNe, List.append_assoc]
                              exact parseIpv6Loop_sound bs (cursor + delOff + 1) headVals (tailVals ++ [gVal]) compIdx k hNextPref hParse
                          · simp only [hc, ↓reduceIte] at hParse
                            by_cases hHead8 : headVals.length ≥ 8
                            · simp [hHead8] at hParse
                            · simp only [hHead8, ↓reduceIte] at hParse
                              have hNeg : compIdx < 0 := by omega
                              have hTnil : tailVals = [] := hNegTail hNeg
                              subst hTnil
                              have hTTnil : tailTexts = [] := by
                                cases tailTexts with | nil => rfl | cons _ _ => simp at hTLen
                              subst hTTnil
                              simp only [hNeg, ↓reduceIte, hCurLt] at hShape
                              have hNextPref : PrefixMatches bs (cursor + delOff + 1) (headVals ++ [gVal]) [] compIdx := by
                                refine ⟨hNextLe, fun _ => rfl, fun _ h0 => by omega,
                                  headTexts ++ [(bs.drop cursor).take delOff], [], by simp [hHLen],
                                  validHexGroup_append_inv hHLen hHAll hValidGrp, rfl, fun _ h => by simp at h, ?_⟩
                                simp only [hNeg, ↓reduceIte, hNextLt]
                                have hHNewNe : (headTexts ++ [(bs.drop cursor).take delOff]).isEmpty = false := by simp
                                simp only [hHNewNe, Bool.false_eq_true, ↓reduceIte]
                                constructor
                                · rw [hTakeStep, hShape.1]
                                  cases hHE : headTexts.isEmpty with
                                  | true =>
                                      have hHnil : headTexts = [] := List.isEmpty_iff.mp hHE
                                      simp [hHnil, joinColon]
                                  | false =>
                                      have hHListNe : headTexts ≠ [] := by
                                        intro hN; subst hN; simp at hHE
                                      simp only [Bool.false_eq_true, ↓reduceIte,
                                        joinColon_append_singleton headTexts _ hHListNe, List.append_assoc]
                                · constructor <;> intro hZ <;> simp_all
                              exact parseIpv6Loop_sound bs (cursor + delOff + 1) (headVals ++ [gVal]) [] compIdx k hNextPref hParse
                  · have hXdF : (isAsciiXdigit (((bs.drop cursor).take delOff).getD 0 0) &&
                        isAsciiXdigit (((bs.drop cursor).take delOff).getD (((bs.drop cursor).take delOff).length - 1) 0)) = false :=
                      Bool.eq_false_iff.mpr hXdOk
                    rw [hXdF] at hParse
                    simp at hParse
              · simp only [hDelim] at hParse
                cases hV4 : parseTheIpv4TextIntoTheKey (bs.drop cursor) with
                | none => simp [hV4] at hParse
                | some v4k =>
                    simp only [hV4] at hParse
                    rw [parseTheIpv4TextIntoTheKey_eq_spec] at hV4
                    by_cases hMax : headVals.length + tailVals.length > (if compIdx ≥ 0 then 5 else 6)
                    · simp [hMax] at hParse
                    · simp only [hMax, ↓reduceIte, finishIpv6Key] at hParse
                      have hBsSplit : bs = bs.take cursor ++ bs.drop cursor := (List.take_append_drop cursor bs).symm
                      by_cases hc : compIdx ≥ 0
                      · simp only [hc, ↓reduceIte] at hParse
                        by_cases hLe7 : headVals.length + (tailVals ++ [
                            UInt16.ofNat ((v4k.bytes.getD 0 0).toNat * 256 + (v4k.bytes.getD 1 0).toNat),
                            UInt16.ofNat ((v4k.bytes.getD 2 0).toNat * 256 + (v4k.bytes.getD 3 0).toNat)]).length ≤ 7
                        · simp only [hLe7, ↓reduceIte, Option.some.injEq] at hParse
                          subst hParse
                          have hSumLe : headVals.length + tailVals.length + 2 ≤ 7 := by
                            simp only [List.length_append, List.length_cons, List.length_nil] at hLe7
                            omega
                          have hNotNeg : ¬ compIdx < 0 := by omega
                          simp only [hNotNeg, ↓reduceIte, hCurLt] at hShape
                          refine ⟨rfl, by simp [encodeUInt16GroupsBE_length, List.length_append, List.length_cons, List.length_nil]; omega,
                            headTexts, headVals, tailTexts, tailVals, some (bs.drop cursor, v4k), true,
                            hHLen, hHAll, hTLen, hTAll, hV4, ?_⟩
                          simp only [↓reduceIte]
                          refine ⟨⟨hLe7, ?_⟩, by simp⟩
                          conv => lhs; rw [hBsSplit]
                          rw [hShape]
                          cases hTE : tailTexts.isEmpty with
                          | true =>
                              have hTnil : tailTexts = [] := List.isEmpty_iff.mp hTE
                              simp [hTnil, joinColon, List.append_assoc]
                          | false =>
                              have hTListNe : tailTexts ≠ [] := by
                                intro hN; subst hN; simp at hTE
                              simp only [Bool.false_eq_true, ↓reduceIte,
                                joinColon_append_singleton tailTexts _ hTListNe, List.append_assoc]
                        · simp only [hLe7, ↓reduceIte] at hParse
                          cases hParse
                      · simp only [hc, ↓reduceIte] at hParse
                        by_cases hEq8 : headVals.length + (tailVals ++ [
                            UInt16.ofNat ((v4k.bytes.getD 0 0).toNat * 256 + (v4k.bytes.getD 1 0).toNat),
                            UInt16.ofNat ((v4k.bytes.getD 2 0).toNat * 256 + (v4k.bytes.getD 3 0).toNat)]).length = 8
                        · simp only [hEq8, ↓reduceIte, Option.some.injEq] at hParse
                          subst hParse
                          have hNeg : compIdx < 0 := by omega
                          have hTnil : tailVals = [] := hNegTail hNeg
                          subst hTnil
                          have hTTnil : tailTexts = [] := by
                            cases tailTexts with | nil => rfl | cons _ _ => simp at hTLen
                          subst hTTnil
                          have hSumEq : headVals.length + 2 = 8 := by
                            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hEq8
                            exact hEq8
                          simp only [hNeg, ↓reduceIte, hCurLt] at hShape
                          refine ⟨rfl, by simp [encodeUInt16GroupsBE_length, List.length_append, List.length_cons, List.length_nil]; omega,
                            headTexts, headVals, [], [], some (bs.drop cursor, v4k), false,
                            hHLen, hHAll, rfl, fun _ h => by simp at h, hV4, ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          refine ⟨⟨by simpa using hEq8, trivial, ?_⟩, ?_⟩
                          · conv => lhs; rw [hBsSplit]
                            rw [hShape.1]
                            cases hHE : headTexts.isEmpty with
                            | true =>
                                have hHnil : headTexts = [] := List.isEmpty_iff.mp hHE
                                simp [hHnil, joinColon]
                            | false =>
                                have hHListNe : headTexts ≠ [] := by
                                  intro hN; subst hN; simp at hHE
                                simp only [Bool.false_eq_true, ↓reduceIte,
                                  joinColon_append_singleton headTexts _ hHListNe, List.append_assoc]
                          · have hZ0 : 8 - (headVals.length + ([] ++ [
                                UInt16.ofNat ((v4k.bytes.getD 0 0).toNat * 256 + (v4k.bytes.getD 1 0).toNat),
                                UInt16.ofNat ((v4k.bytes.getD 2 0).toNat * 256 + (v4k.bytes.getD 3 0).toNat)]).length) = 0 := by
                              simp only [List.length_append, List.length_cons, List.length_nil]; omega
                            rw [hZ0]
                        · simp only [hEq8, ↓reduceIte] at hParse
                          cases hParse
      | none =>
          simp only [hDelim] at hParse
          by_cases hLenBad : (bs.drop cursor).length == 0 ∨ (bs.drop cursor).length > 4
          · have hCond : ((bs.drop cursor).length == 0 || decide ((bs.drop cursor).length > 4)) = true := by
              rcases hLenBad with h | h
              · simp only [h, Bool.true_or]
              · simp only [decide_eq_true h, Bool.or_true]
            rw [hCond] at hParse; simp at hParse
          · have hGroupLen1 : 1 ≤ (bs.drop cursor).length := by
              have hN0 : ¬ (bs.drop cursor).length == 0 := fun h => hLenBad (Or.inl h)
              have hNe0 : (bs.drop cursor).length ≠ 0 := fun h => hN0 (beq_iff_eq.mpr h)
              omega
            have hGroupLen4 : (bs.drop cursor).length ≤ 4 := by
              have hN4 : ¬ (bs.drop cursor).length > 4 := fun h => hLenBad (Or.inr h)
              omega
            have hCondF : ((bs.drop cursor).length == 0 || decide ((bs.drop cursor).length > 4)) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not]
              exact ⟨by omega, by omega⟩
            simp only [hCondF, Bool.false_eq_true, ↓reduceIte] at hParse
            by_cases hXdOk : (isAsciiXdigit ((bs.drop cursor).getD 0 0) &&
                isAsciiXdigit ((bs.drop cursor).getD ((bs.drop cursor).length - 1) 0)) = true
            · have hXdBoth : isAsciiXdigit ((bs.drop cursor).getD 0 0) = true ∧
                  isAsciiXdigit ((bs.drop cursor).getD ((bs.drop cursor).length - 1) 0) = true := by
                simpa [Bool.and_eq_true] using hXdOk
              simp only [hXdOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hParse
              cases hHex : c3ToUShortHex (bs.drop cursor) with
              | none => simp [hHex] at hParse
              | some gVal =>
                  simp only [hHex] at hParse
                  have hValidGrp : validHexGroup (bs.drop cursor) gVal := by
                    obtain ⟨hAllXd, hValNat⟩ := (c3ToUShortHex_eq_strictHex hGroupLen1 hGroupLen4
                      hXdBoth.1 hXdBoth.2 gVal).mp hHex
                    exact ⟨hGroupLen1, hGroupLen4, hAllXd, hValNat⟩
                  have hBsSplit : bs = bs.take cursor ++ bs.drop cursor := (List.take_append_drop cursor bs).symm
                  by_cases hc : compIdx ≥ 0
                  · simp only [hc, ↓reduceIte] at hParse
                    by_cases hTail8 : tailVals.length ≥ 8
                    · simp [hTail8] at hParse
                    · simp only [hTail8, ↓reduceIte] at hParse
                      have hNotNeg : ¬ compIdx < 0 := by omega
                      simp only [hNotNeg, ↓reduceIte, hCurLt] at hShape
                      have hNextPref : PrefixMatches bs bs.length headVals (tailVals ++ [gVal]) compIdx := by
                        refine ⟨Nat.le_refl _, fun h => by omega, fun h => by omega,
                          headTexts, tailTexts ++ [bs.drop cursor], hHLen, hHAll,
                          by simp [hTLen], validHexGroup_append_inv hTLen hTAll hValidGrp, ?_⟩
                        simp only [hNotNeg, ↓reduceIte, Nat.lt_irrefl, List.take_length]
                        have hTNe : (tailTexts ++ [bs.drop cursor]).isEmpty = false := by simp
                        simp only [hTNe, Bool.false_eq_true, ↓reduceIte]
                        conv => lhs; rw [hBsSplit]
                        rw [hShape]
                        cases hTE : tailTexts.isEmpty with
                        | true =>
                            have hTnil : tailTexts = [] := List.isEmpty_iff.mp hTE
                            simp [hTnil, joinColon, List.append_assoc]
                        | false =>
                            have hTListNe : tailTexts ≠ [] := by
                              intro hN; subst hN; simp at hTE
                            simp only [Bool.false_eq_true, ↓reduceIte,
                              joinColon_append_singleton tailTexts _ hTListNe, List.append_assoc, List.append_nil]
                      exact parseIpv6Loop_sound bs bs.length headVals (tailVals ++ [gVal]) compIdx k hNextPref hParse
                  · simp only [hc, ↓reduceIte] at hParse
                    by_cases hHead8 : headVals.length ≥ 8
                    · simp [hHead8] at hParse
                    · simp only [hHead8, ↓reduceIte] at hParse
                      have hNeg : compIdx < 0 := by omega
                      have hTnil : tailVals = [] := hNegTail hNeg
                      subst hTnil
                      have hTTnil : tailTexts = [] := by
                        cases tailTexts with | nil => rfl | cons _ _ => simp at hTLen
                      subst hTTnil
                      simp only [hNeg, ↓reduceIte, hCurLt] at hShape
                      have hNextPref : PrefixMatches bs bs.length (headVals ++ [gVal]) [] compIdx := by
                        refine ⟨Nat.le_refl _, fun _ => rfl, fun _ h0 => by omega,
                          headTexts ++ [bs.drop cursor], [], by simp [hHLen],
                          validHexGroup_append_inv hHLen hHAll hValidGrp, rfl, fun _ h => by simp at h, ?_⟩
                        simp only [hNeg, ↓reduceIte, Nat.lt_irrefl, List.take_length]
                        have hHNewNe : (headTexts ++ [bs.drop cursor]).isEmpty = false := by simp
                        simp only [hHNewNe, Bool.false_eq_true, ↓reduceIte]
                        constructor
                        · conv => lhs; rw [hBsSplit]
                          rw [hShape.1]
                          cases hHE : headTexts.isEmpty with
                          | true =>
                              have hHnil : headTexts = [] := List.isEmpty_iff.mp hHE
                              simp [hHnil, joinColon]
                          | false =>
                              have hHListNe : headTexts ≠ [] := by
                                intro hN; subst hN; simp at hHE
                              simp only [Bool.false_eq_true, ↓reduceIte,
                                joinColon_append_singleton headTexts _ hHListNe, List.append_assoc, List.append_nil]
                        · constructor <;> intro hZ
                          · omega
                          · simp at hZ
                      exact parseIpv6Loop_sound bs bs.length (headVals ++ [gVal]) [] compIdx k hNextPref hParse
            · have hXdF : (isAsciiXdigit ((bs.drop cursor).getD 0 0) &&
                  isAsciiXdigit ((bs.drop cursor).getD ((bs.drop cursor).length - 1) 0)) = false :=
                Bool.eq_false_iff.mpr hXdOk
              rw [hXdF] at hParse
              simp at hParse
termination_by bs.length - cursor
decreasing_by all_goals omega

theorem parseTheIpv6TextIntoTheKey_sound_spec {bs : List UInt8} {k : AddressKey}
    (h : parseTheIpv6TextIntoTheKey bs = some k) :
    Ipv6TextSpec bs k := by
  cases bs with
  | nil => simp [parseTheIpv6TextIntoTheKey] at h
  | cons b0 rest =>
      simp only [parseTheIpv6TextIntoTheKey] at h
      by_cases hb0 : b0 == 58
      · simp only [hb0, ↓reduceIte] at h
        have hb0Eq : b0 = 58 := beq_iff_eq.mp hb0
        subst hb0Eq
        cases rest with
        | nil => simp at h
        | cons b1 tail =>
            simp only at h
            by_cases hb1 : b1 != 58
            · simp [hb1] at h
            · have hb1Eq : b1 = 58 := by simpa using hb1
              subst hb1Eq
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
              cases tail with
              | nil =>
                  simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  refine ⟨rfl, by simp, [], [], [], [], none, true, rfl, fun _ h => by simp at h,
                    rfl, fun _ h => by simp at h, trivial, ⟨⟨by decide, by simp [joinColon]⟩, by decide⟩⟩
              | cons c cs =>
                  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
                  have hPref : PrefixMatches (58 :: 58 :: c :: cs) 2 [] [] 0 := by
                    refine ⟨by simp, fun h => by omega, fun h => by omega, [], [], rfl,
                      fun _ h => by simp at h, rfl, fun _ h => by simp at h, ?_⟩
                    simp [joinColon]
                  exact parseIpv6Loop_sound (58 :: 58 :: c :: cs) 2 [] [] 0 k hPref h
      · have hb0F : (b0 == 58) = false := Bool.eq_false_iff.mpr hb0
        simp only [hb0F, Bool.false_eq_true, ↓reduceIte] at h
        have hNe58 : b0 ≠ 58 := fun hEq => hb0 (beq_iff_eq.mpr hEq)
        have hPref : PrefixMatches (b0 :: rest) 0 [] [] (-1) := by
          refine ⟨by simp, fun _ => rfl, fun _ _ => by simpa [List.getD] using hNe58,
            [], [], rfl, fun _ h => by simp at h, rfl, fun _ h => by simp at h, ?_⟩
          simp
        exact parseIpv6Loop_sound (b0 :: rest) 0 [] [] (-1) k hPref h

theorem joinColon_length_bound : ∀ (xs : List (List UInt8)),
    (∀ i, i < xs.length → (xs.getD i []).length ≤ 4) →
    (joinColon xs).length ≤ xs.length * 5 ∧
    (xs ≠ [] → (joinColon xs).length + 1 ≤ xs.length * 5) := by
  intro xs hAll
  induction xs with
  | nil => simp [joinColon]
  | cons y ys ih =>
      cases ys with
      | nil =>
          have hy := hAll 0 (by simp)
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hy
          simp only [joinColon, List.length_cons, List.length_nil]
          exact ⟨by omega, fun _ => by omega⟩
      | cons z zs =>
          have hy := hAll 0 (by simp)
          simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hy
          have hRest : ∀ i, i < (z :: zs).length → ((z :: zs).getD i []).length ≤ 4 := by
            intro i hi
            simpa [List.getD] using hAll (i + 1) (by simp at hi ⊢; omega)
          have ih' := (ih hRest).2 (by simp)
          simp only [joinColon, List.length_append, List.length_cons, List.length_nil] at ih' ⊢
          exact ⟨by omega, fun _ => by omega⟩

theorem parseTheIpv6TextIntoTheKey_len_bound {bs : List UInt8} {k : AddressKey}
    (h : parseTheIpv6TextIntoTheKey bs = some k) : bs.length ≤ 45 := by
  obtain ⟨_, _, headTexts, headVals, tailTexts, tailHexVals, ipv4Tail, hasComp,
    hHLen, hHAll, hTLen, hTAll, hV4, hCond, _⟩ := parseTheIpv6TextIntoTheKey_sound_spec h
  have hHBound : ∀ i, i < headTexts.length → (headTexts.getD i []).length ≤ 4 :=
    fun i hi => (hHAll i hi).2.1
  have hTBound : ∀ i, i < tailTexts.length → (tailTexts.getD i []).length ≤ 4 :=
    fun i hi => (hTAll i hi).2.1
  have hJL := joinColon_length_bound headTexts hHBound
  have hJR := joinColon_length_bound tailTexts hTBound
  cases hasComp
  · simp only [Bool.false_eq_true, ↓reduceIte] at hCond
    obtain ⟨hSum, hTnil, hBsEq⟩ := hCond
    rw [hTnil] at hSum
    rw [hBsEq]
    rcases hV : ipv4Tail with _ | ⟨v4bs, v4k⟩
    · simp only [List.append_nil] at hSum ⊢
      have := hJL.1
      omega
    · rw [hV] at hSum hV4
      simp only at hV4
      rw [← parseTheIpv4TextIntoTheKey_eq_spec] at hV4
      have hv4Len := parseTheIpv4TextIntoTheKey_len_bound hV4
      simp only [List.length_nil, Nat.zero_add, List.length_append, List.length_cons] at hSum
      have hH6 : headTexts.length = 6 := by omega
      cases headTexts with
      | nil => simp at hH6
      | cons _ _ =>
          have hJLS := hJL.2 (by simp)
          rw [joinColon_append_singleton _ _ (by simp)]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
  · simp only [↓reduceIte] at hCond
    obtain ⟨hSum, hBsEq⟩ := hCond
    rw [hBsEq]
    rcases hV : ipv4Tail with _ | ⟨v4bs, v4k⟩
    · simp only [List.append_nil, List.length_nil, List.length_append,
        List.length_cons] at hSum ⊢
      have := hJL.1
      have := hJR.1
      omega
    · rw [hV] at hSum hV4
      simp only at hV4
      rw [← parseTheIpv4TextIntoTheKey_eq_spec] at hV4
      have hv4Len := parseTheIpv4TextIntoTheKey_len_bound hV4
      simp only [List.length_append, List.length_cons, List.length_nil] at hSum ⊢
      have := hJL.1
      have := hJR.1
      cases tailTexts with
      | nil =>
          simp only [List.nil_append, joinColon]
          omega
      | cons _ _ =>
          rw [joinColon_append_singleton _ _ (by simp)]
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega

theorem parseTheIpv6TextIntoTheKey_rejects_empty_and_single_leading_colon :
    parseTheIpv6TextIntoTheKey [] = none ∧
    parseTheIpv6TextIntoTheKey [58] = none ∧
    ∀ (b : UInt8) (rest : List UInt8), b ≠ 58 →
      parseTheIpv6TextIntoTheKey (58 :: b :: rest) = none := by
  refine ⟨rfl, rfl, ?_⟩
  intro b rest hb
  have hbNe : (b != 58) = true := bne_iff_ne.mpr hb
  simp [parseTheIpv6TextIntoTheKey, hbNe]

theorem joinColon_last_not_58 : ∀ (xs : List (List UInt8)),
    xs ≠ [] →
    (∀ i, i < xs.length → (xs.getD i []).length ≥ 1 ∧
      (xs.getD i []).getD ((xs.getD i []).length - 1) 0 ≠ 58) →
    (joinColon xs).length ≥ 1 ∧
    (joinColon xs).getD ((joinColon xs).length - 1) 0 ≠ 58 := by
  intro xs hNe hAll
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
      cases ys with
      | nil =>
          simpa [joinColon, List.getD] using hAll 0 (by simp)
      | cons z zs =>
          have ih' := ih (by simp) (fun i hi => by
            simpa [List.getD] using hAll (i + 1) (by simp at hi ⊢; omega))
          simp only [joinColon]
          have hAppLast : ∀ (a b : List UInt8), b.length ≥ 1 →
              (a ++ b).length ≥ 1 ∧ (a ++ b).getD ((a ++ b).length - 1) 0 = b.getD (b.length - 1) 0 := by
            intro a b hb
            refine ⟨by simp; omega, ?_⟩
            have hIdx : a.length ≤ a.length + b.length - 1 := by omega
            simp only [List.getD, List.length_append, List.getElem?_append_right hIdx]
            have hSub : a.length + b.length - 1 - a.length = b.length - 1 := by omega
            rw [hSub]
          have hStep := hAppLast (y ++ [58]) (joinColon (z :: zs)) ih'.1
          refine ⟨hStep.1, ?_⟩
          rw [hStep.2]
          exact ih'.2

theorem parseTheIpv4TextIntoTheKey_not_mem_58 {v4bs : List UInt8} {v4k : AddressKey}
    (hv4 : parseTheIpv4TextIntoTheKey v4bs = some v4k) : (58 : UInt8) ∉ v4bs := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec] at hv4
  simp only [parseIpv4Spec] at hv4
  split at hv4
  · rename_i o0 o1 o2 o3 hSplit
    split at hv4
    · rename_i hOcts
      simp only [Bool.and_eq_true] at hOcts
      intro hMem
      have hNot58 : ∀ (xs : List UInt8) (curRev : List UInt8),
          (58 : UInt8) ∈ xs → (58 : UInt8) ∉ curRev →
          ∃ o ∈ splitOnByteGo xs 46 curRev, (58 : UInt8) ∈ o := by
        intro xs
        induction xs with
        | nil => intro _ hm _; simp at hm
        | cons x xs ih =>
            intro curRev hm hNotCur
            simp only [splitOnByteGo]
            by_cases hx : x == 46
            · simp only [hx, ↓reduceIte]
              have hx46 : x = 46 := beq_iff_eq.mp hx
              subst hx46
              rcases List.mem_cons.mp hm with hC | hm'
              · cases hC
              · obtain ⟨o, ho, h58o⟩ := ih [] hm' (by simp)
                exact ⟨o, by simp [ho], h58o⟩
            · have hxF : (x == 46) = false := Bool.eq_false_iff.mpr hx
              simp only [hxF, Bool.false_eq_true, ↓reduceIte]
              rcases List.mem_cons.mp hm with rfl | hm'
              · obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (58 :: curRev) 46
                refine ⟨(58 :: curRev).reverse ++ sfx, by rw [hEq]; simp, ?_⟩
                exact List.mem_append_left _ (by simp)
              · by_cases h58x : x = 58
                · subst h58x
                  obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (58 :: curRev) 46
                  exact ⟨(58 :: curRev).reverse ++ sfx, by rw [hEq]; simp,
                    List.mem_append_left _ (by simp)⟩
                · exact ih (x :: curRev) hm' (by simp [hNotCur, Ne.symm h58x])
      obtain ⟨o, hoMem, ho58⟩ := hNot58 v4bs [] hMem (by simp)
      change o ∈ splitOnByte v4bs 46 at hoMem
      rw [hSplit] at hoMem
      have hBad := validIpv4Octet_false_of_non_digit ho58 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoMem
      rcases hoMem with rfl | rfl | rfl | rfl <;> simp_all
    · cases hv4
  · cases hv4

theorem parseTheIpv6TextIntoTheKey_rejects_trailing_single_colon {bs : List UInt8}
    (_hLen : bs.length ≥ 2) (hLast : bs.getD (bs.length - 1) 0 = 58)
    (hPrev : bs.getD (bs.length - 2) 0 ≠ 58) :
    parseTheIpv6TextIntoTheKey bs = none := by
  cases hRes : parseTheIpv6TextIntoTheKey bs with
  | none => rfl
  | some k =>
      exfalso
      obtain ⟨_, _, headTexts, headVals, tailTexts, tailHexVals, ipv4Tail, hasComp,
        hHLen, hHAll, hTLen, hTAll, hV4, hCond, _⟩ := parseTheIpv6TextIntoTheKey_sound_spec hRes
      have hHexLast : ∀ (ts : List (List UInt8)) (vs : List UInt16),
          ts.length = vs.length →
          (∀ i, i < ts.length → validHexGroup (ts.getD i []) (vs.getD i 0)) →
          ∀ i, i < ts.length → (ts.getD i []).length ≥ 1 ∧
            (ts.getD i []).getD ((ts.getD i []).length - 1) 0 ≠ 58 := by
        intro ts vs _ hAll i hi
        have hv := hAll i hi
        refine ⟨hv.1, ?_⟩
        have hLt : (ts.getD i []).length - 1 < (ts.getD i []).length := by
          have := hv.1; omega
        have hMem : (ts.getD i []).getD ((ts.getD i []).length - 1) 0 ∈ ts.getD i [] := by
          have hLt' : (ts.getD i []).length - 1 < (ts.getD i []).length := hLt
          generalize hXs : ts.getD i [] = xs at hLt' ⊢
          cases xs with
          | nil => simp at hLt'
          | cons z zs =>
              have hEq : (z :: zs).getD ((z :: zs).length - 1) 0 = (z :: zs)[(z :: zs).length - 1] := by
                simp [List.getD]
              rw [hEq]
              exact List.getElem_mem _
        have hXd := List.all_eq_true.mp hv.2.2.1 _ hMem
        intro h58
        rw [h58] at hXd
        simp [isAsciiXdigit] at hXd
      have hV4Last : ∀ (v4bs : List UInt8) (v4k : AddressKey),
          parseIpv4Spec v4bs = some v4k →
          v4bs.length ≥ 1 ∧ v4bs.getD (v4bs.length - 1) 0 ≠ 58 := by
        intro v4bs v4k hv4
        rw [← parseTheIpv4TextIntoTheKey_eq_spec] at hv4
        have hNotEmpty : v4bs ≠ [] := by
          intro hE; subst hE; simp [parseTheIpv4TextIntoTheKey, parseIpv4Loop] at hv4
        have hLen1 : v4bs.length ≥ 1 := by
          cases v4bs with | nil => contradiction | cons _ _ => simp
        refine ⟨hLen1, ?_⟩
        intro h58
        have hLt : v4bs.length - 1 < v4bs.length := by omega
        have hMem : (58 : UInt8) ∈ v4bs := by
          rw [← h58]
          cases hV4L : v4bs with
          | nil => simp [hV4L] at hLt
          | cons z zs =>
              have hEq : (z :: zs).getD ((z :: zs).length - 1) 0 = (z :: zs)[(z :: zs).length - 1] := by
                simp [List.getD]
              rw [hEq]
              exact List.getElem_mem _
        exact parseTheIpv4TextIntoTheKey_not_mem_58 hv4 hMem
      have hRightNe58 : ∀ (rightParts : List (List UInt8)),
          rightParts ≠ [] →
          (∀ i, i < rightParts.length → (rightParts.getD i []).length ≥ 1 ∧
            (rightParts.getD i []).getD ((rightParts.getD i []).length - 1) 0 ≠ 58) →
          (joinColon rightParts).length ≥ 1 ∧
          (joinColon rightParts).getD ((joinColon rightParts).length - 1) 0 ≠ 58 :=
        joinColon_last_not_58
      have hAppLast : ∀ (a b : List UInt8), b.length ≥ 1 →
          (a ++ b).getD ((a ++ b).length - 1) 0 = b.getD (b.length - 1) 0 := by
        intro a b hb
        have hIdx : a.length ≤ a.length + b.length - 1 := by omega
        simp only [List.getD, List.length_append, List.getElem?_append_right hIdx]
        have hSub : a.length + b.length - 1 - a.length = b.length - 1 := by omega
        rw [hSub]
      rcases hV : ipv4Tail with _ | ⟨v4bs, v4k⟩
      · rw [hV] at hCond hV4
        cases hasComp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hCond
          obtain ⟨hSum, hTnil, hBsEq⟩ := hCond
          rw [hTnil] at hSum
          simp only [List.append_nil] at hBsEq
          have hHNe : headTexts ≠ [] := by
            intro hE; subst hE; simp at hHLen hSum
            omega
          have hLastNot := (hRightNe58 headTexts hHNe (hHexLast headTexts headVals hHLen hHAll)).2
          rw [← hBsEq] at hLastNot
          exact hLastNot hLast
        · simp only [↓reduceIte] at hCond
          obtain ⟨_, hBsEq⟩ := hCond
          simp only [List.append_nil] at hBsEq
          cases hT : tailTexts.isEmpty with
          | true =>
              have hTNil : tailTexts = [] := List.isEmpty_iff.mp hT
              rw [hTNil] at hBsEq
              simp only [joinColon, List.append_nil] at hBsEq
              rw [hBsEq] at hPrev
              have hLenEq : (joinColon headTexts ++ [58, 58]).length - 2 = (joinColon headTexts).length := by simp
              rw [hLenEq] at hPrev
              have hAt : (joinColon headTexts ++ [58, 58]).getD (joinColon headTexts).length 0 = 58 := by
                simp [List.getD]
              exact hPrev hAt
          | false =>
              have hTNe : tailTexts ≠ [] := fun hE => by subst hE; simp at hT
              have hJC := hRightNe58 tailTexts hTNe (hHexLast tailTexts tailHexVals hTLen hTAll)
              have hAL := hAppLast (joinColon headTexts ++ [58, 58]) (joinColon tailTexts) hJC.1
              rw [← hBsEq] at hAL
              rw [← hAL, hLast] at hJC
              exact hJC.2 rfl
      · rw [hV] at hCond hV4
        cases hasComp
        · simp only [Bool.false_eq_true, ↓reduceIte] at hCond
          obtain ⟨_, hTnil, hBsEq⟩ := hCond
          have hAllProp : ∀ i, i < (headTexts ++ [v4bs]).length →
              ((headTexts ++ [v4bs]).getD i []).length ≥ 1 ∧
              ((headTexts ++ [v4bs]).getD i []).getD (((headTexts ++ [v4bs]).getD i []).length - 1) 0 ≠ 58 := by
            intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hLt : i < headTexts.length
            · have hGet : (headTexts ++ [v4bs]).getD i [] = headTexts.getD i [] := by
                simp [List.getD, List.getElem?_append_left hLt]
              rw [hGet]; exact hHexLast headTexts headVals hHLen hHAll i hLt
            · have hiEq : i = headTexts.length := by omega
              subst hiEq
              have hGet : (headTexts ++ [v4bs]).getD headTexts.length [] = v4bs := by
                simp [List.getD]
              rw [hGet]; exact hV4Last v4bs v4k hV4
          have hLastNot := (hRightNe58 (headTexts ++ [v4bs]) (by simp) hAllProp).2
          rw [← hBsEq] at hLastNot
          exact hLastNot hLast
        · simp only [↓reduceIte] at hCond
          obtain ⟨_, hBsEq⟩ := hCond
          have hRProp : ∀ i, i < (tailTexts ++ [v4bs]).length →
              ((tailTexts ++ [v4bs]).getD i []).length ≥ 1 ∧
              ((tailTexts ++ [v4bs]).getD i []).getD (((tailTexts ++ [v4bs]).getD i []).length - 1) 0 ≠ 58 := by
            intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hLt : i < tailTexts.length
            · have hGet : (tailTexts ++ [v4bs]).getD i [] = tailTexts.getD i [] := by
                simp [List.getD, List.getElem?_append_left hLt]
              rw [hGet]; exact hHexLast tailTexts tailHexVals hTLen hTAll i hLt
            · have hiEq : i = tailTexts.length := by omega
              subst hiEq
              have hGet : (tailTexts ++ [v4bs]).getD tailTexts.length [] = v4bs := by
                simp [List.getD]
              rw [hGet]; exact hV4Last v4bs v4k hV4
          have hJC := hRightNe58 (tailTexts ++ [v4bs]) (by simp) hRProp
          have hAL := hAppLast (joinColon headTexts ++ [58, 58]) (joinColon (tailTexts ++ [v4bs])) hJC.1
          rw [← hBsEq] at hAL
          rw [← hAL, hLast] at hJC
          exact hJC.2 rfl

-- 3D. parseTheAddress Theorems

theorem parseTheAddress_props {bs : List UInt8} {k : AddressKey}
    (h : parseTheAddress bs = some k) :
    k.kind ≠ .empty ∧ k.bytes.length = 16 := by
  simp only [parseTheAddress] at h
  split at h
  · cases h
  · cases h4 : parseTheIpv4TextIntoTheKey (trimLeftBytes bs isAsciiBlank) with
    | some k4 =>
        simp only [h4] at h
        cases h
        obtain ⟨hk, hlen, _⟩ := parseTheIpv4TextIntoTheKey_props h4
        exact ⟨by simp [hk], hlen⟩
    | none =>
        simp only [h4] at h
        cases h6 : parseTheIpv6TextIntoTheKey (trimLeftBytes bs isAsciiBlank) with
        | none => simp [h6] at h
        | some k6 =>
            simp only [h6] at h
            obtain ⟨hk, hlen⟩ := parseTheIpv6TextIntoTheKey_props h6
            split at h
            · cases h
              refine ⟨by simp, ?_⟩
              simp [hlen]
            · cases h
              exact ⟨by simp [hk], hlen⟩

theorem parseTheAddress_trim_left_space_tab (bs : List UInt8) :
    parseTheAddress (32 :: bs) = parseTheAddress bs ∧
    parseTheAddress (9 :: bs) = parseTheAddress bs := by
  have hS : trimLeftBytes (32 :: bs) isAsciiBlank = trimLeftBytes bs isAsciiBlank := by
    simp [trimLeftBytes, isAsciiBlank]
  have hT : trimLeftBytes (9 :: bs) isAsciiBlank = trimLeftBytes bs isAsciiBlank := by
    simp [trimLeftBytes, isAsciiBlank]
  constructor <;> simp [parseTheAddress, hS, hT]

theorem parseTheIpv4TextIntoTheKey_mem_46 {v4 : List UInt8} {k4 : AddressKey}
    (hv4 : parseTheIpv4TextIntoTheKey v4 = some k4) : (46 : UInt8) ∈ v4 := by
  rw [parseTheIpv4TextIntoTheKey_eq_spec] at hv4
  simp only [parseIpv4Spec] at hv4
  split at hv4
  · rename_i o0 o1 o2 o3 hSplit
    have : ∀ (xs curRev : List UInt8) (a b c d : List UInt8),
        splitOnByteGo xs 46 curRev = [a, b, c, d] → (46 : UInt8) ∈ xs := by
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ h; simp [splitOnByteGo] at h
      | cons x xs ih =>
          intro curRev a b c d h
          simp only [splitOnByteGo] at h
          by_cases hx : x == 46
          · have : x = 46 := beq_iff_eq.mp hx; subst this; simp
          · have hxF : (x == 46) = false := Bool.eq_false_iff.mpr hx
            simp only [hxF, Bool.false_eq_true, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih (x :: curRev) a b c d h)
    exact this v4 [] o0 o1 o2 o3 hSplit
  · cases hv4

theorem parseTheAddress_ipv4_mapped_folds {v4 : List UInt8} {k4 : AddressKey}
    (hv4 : parseTheIpv4TextIntoTheKey v4 = some k4) :
    (∃ km, parseTheAddress ([58, 58, 102, 102, 102, 102, 58] ++ v4) = some km ∧
      km.kind = .ipv4 ∧ addressKeyEq km k4 = true) ∧
    (∃ kM, parseTheAddress ([58, 58, 70, 70, 70, 70, 58] ++ v4) = some kM ∧
      kM.kind = .ipv4 ∧ addressKeyEq kM k4 = true) := by
  have helper : ∀ (fByte : UInt8), fByte = 102 ∨ fByte = 70 →
      ∃ km, parseTheAddress ([58, 58, fByte, fByte, fByte, fByte, 58] ++ v4) = some km ∧
        km.kind = .ipv4 ∧ addressKeyEq km k4 = true := by
    intro fByte hf
    have hTrim : trimLeftBytes ([58, 58, fByte, fByte, fByte, fByte, 58] ++ v4) isAsciiBlank =
        [58, 58, fByte, fByte, fByte, fByte, 58] ++ v4 := by
      simp [trimLeftBytes, isAsciiBlank]
    have hNotV4 : parseTheIpv4TextIntoTheKey ([58, 58, fByte, fByte, fByte, fByte, 58] ++ v4) = none := by
      simp [parseTheIpv4TextIntoTheKey, parseIpv4Loop, isAsciiDigit]
    have hFHex : c3ToUShortHex [fByte, fByte, fByte, fByte] = some 0xffff := by
      rcases hf with rfl | rfl <;> decide
    have hFXd : isAsciiXdigit fByte = true := by
      rcases hf with rfl | rfl <;> decide
    have hNot58 : (58 : UInt8) ∉ v4 := parseTheIpv4TextIntoTheKey_not_mem_58 hv4
    have hHas46 : (46 : UInt8) ∈ v4 := parseTheIpv4TextIntoTheKey_mem_46 hv4
    have hNotV4Empty : v4 ≠ [] := by
      intro hE; subst hE; simp at hHas46
    have hFindDot : ∀ (xs : List UInt8), (58 : UInt8) ∉ xs → (46 : UInt8) ∈ xs →
        ∃ k, firstColonOrDotOffset xs = some (k, true) := by
      intro xs
      induction xs with
      | nil => intro _ hm; simp at hm
      | cons x xs ih =>
          intro h58 hm
          simp only [firstColonOrDotOffset]
          by_cases hx46 : x == 46
          · exact ⟨0, by simp [hx46]⟩
          · have hx46F : (x == 46) = false := Bool.eq_false_iff.mpr hx46
            have hx58 : x ≠ 58 := fun h => h58 (by simp [h])
            have hx58F : (x == 58) = false := beq_false_of_ne hx58
            simp only [hx46F, hx58F, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp at hx46
            · obtain ⟨k, hk⟩ := ih (fun h => h58 (by simp [h])) hm'
              exact ⟨k + 1, by simp [hk]⟩
    obtain ⟨dotIdx, hDot⟩ := hFindDot v4 hNot58 hHas46
    have hv4_0 : ∀ c cs, v4 = c :: cs → c ≠ 58 := fun c cs hEq => by
      subst hEq; exact fun hc => hNot58 (by simp [hc])
    cases v4 with
    | nil => contradiction
    | cons c cs =>
        have hcNe58 : c ≠ 58 := hv4_0 c cs rfl
        have hFullInput : [58, 58, fByte, fByte, fByte, fByte, 58] ++ (c :: cs) =
            58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs := rfl
        have hF46 : fByte ≠ 46 ∧ fByte ≠ 58 := by
          rcases hf with rfl | rfl <;> constructor <;> decide
        have hDel4 : firstColonOrDotOffset (fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) = some (4, false) := by
          have hb46 : (fByte == 46) = false := beq_false_of_ne hF46.1
          have hb58 : (fByte == 58) = false := beq_false_of_ne hF46.2
          simp [firstColonOrDotOffset, hb46, hb58]
        have hStep1 : parseTheIpv6TextIntoTheKey (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) =
            parseIpv6Loop (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) 2 [] [] 0 := by
          simp [parseTheIpv6TextIntoTheKey]
        have hStep2 : parseIpv6Loop (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) 2 [] [] 0 =
            parseIpv6Loop (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) 7 [] [0xffff] 0 := by
          rw [parseIpv6Loop]
          have hLt : 2 < (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs).length := by simp
          have hOut : ¬ 2 ≥ (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs).length := by omega
          have hB2 : ((58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs)[2] == 58) = false :=
            beq_false_of_ne hF46.2
          simp only [↓reduceDIte, hB2, Bool.false_eq_true, List.drop_succ_cons,
            List.drop_zero, hDel4, List.take_succ_cons, List.take_zero, List.length_cons,
            List.length_nil, Nat.reduceAdd,
            List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ,
            hFXd, Bool.and_self, Bool.not_true, hFHex, ge_iff_le, Nat.reduceLeDiff, ↓reduceIte,
            List.nil_append]
          simp
        have hStep3 : parseIpv6Loop (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs) 7 [] [0xffff] 0 =
            finishIpv6Key [] [0xffff,
              UInt16.ofNat ((k4.bytes.getD 0 0).toNat * 256 + (k4.bytes.getD 1 0).toNat),
              UInt16.ofNat ((k4.bytes.getD 2 0).toNat * 256 + (k4.bytes.getD 3 0).toNat)] 0 := by
          rw [parseIpv6Loop]
          have hOut : ¬ 7 ≥ (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs).length := by
            simp
          have hB7 : ((58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs)[7] == 58) = false :=
            beq_false_of_ne hcNe58
          have hDrop7 : (58 :: 58 :: fByte :: fByte :: fByte :: fByte :: 58 :: c :: cs).drop 7 = c :: cs := rfl
          simp only [hOut, ↓reduceDIte, hB7, Bool.false_eq_true, hDrop7, hDot, hv4]
          rfl
        have hFinish : finishIpv6Key [] [0xffff,
            UInt16.ofNat ((k4.bytes.getD 0 0).toNat * 256 + (k4.bytes.getD 1 0).toNat),
            UInt16.ofNat ((k4.bytes.getD 2 0).toNat * 256 + (k4.bytes.getD 3 0).toNat)] 0 =
            some {
              bytes := theIpv4MappedPrefixBytes ++
                [k4.bytes.getD 0 0, k4.bytes.getD 1 0, k4.bytes.getD 2 0, k4.bytes.getD 3 0],
              kind := .ipv6
            } := by
          have hComp : ((0 : Int) ≥ 0) := Int.le_refl 0
          simp only [finishIpv6Key, hComp, ↓reduceIte, List.length_nil,
            List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceSub,
            List.nil_append, List.replicate, List.cons_append, encodeUInt16GroupsBE,
            theIpv4MappedPrefixBytes]
          have hSplit16 : ∀ (a b : UInt8),
              ((UInt16.ofNat (a.toNat * 256 + b.toNat)).toNat / 256).toUInt8 = a ∧
              ((UInt16.ofNat (a.toNat * 256 + b.toNat)).toNat % 256).toUInt8 = b := by
            intro a b
            have ha : a.toNat < 256 := a.toBitVec.isLt
            have hb : b.toNat < 256 := b.toBitVec.isLt
            have hMod : (UInt16.ofNat (a.toNat * 256 + b.toNat)).toNat = a.toNat * 256 + b.toNat := by
              rw [UInt16.toNat_ofNat']
              exact Nat.mod_eq_of_lt (by omega)
            rw [hMod]
            have hDiv : (a.toNat * 256 + b.toNat) / 256 = a.toNat := by omega
            have hRem : (a.toNat * 256 + b.toNat) % 256 = b.toNat := by omega
            rw [hDiv, hRem]
            exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
              simp [Nat.toUInt8])),
              UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
              simp [Nat.toUInt8]))⟩
          have h01 := hSplit16 (k4.bytes.getD 0 0) (k4.bytes.getD 1 0)
          have h23 := hSplit16 (k4.bytes.getD 2 0) (k4.bytes.getD 3 0)
          rw [h01.1, h01.2, h23.1, h23.2]
          have hZ : (UInt16.toNat 0 / 256).toUInt8 = 0 := by decide
          have hZ2 : (UInt16.toNat 0 % 256).toUInt8 = 0 := by decide
          have hFF : (UInt16.toNat 65535 / 256).toUInt8 = 255 := by decide
          have hFF2 : (UInt16.toNat 65535 % 256).toUInt8 = 255 := by decide
          rw [hZ, hZ2, hFF, hFF2]
        have h6 : parseTheIpv6TextIntoTheKey ([58, 58, fByte, fByte, fByte, fByte, 58] ++ (c :: cs)) =
            some {
              bytes := theIpv4MappedPrefixBytes ++
                [k4.bytes.getD 0 0, k4.bytes.getD 1 0, k4.bytes.getD 2 0, k4.bytes.getD 3 0],
              kind := .ipv6
            } := by
          rw [hFullInput, hStep1, hStep2, hStep3, hFinish]
        refine ⟨{
          bytes := [k4.bytes.getD 0 0, k4.bytes.getD 1 0, k4.bytes.getD 2 0, k4.bytes.getD 3 0] ++
            (theIpv4MappedPrefixBytes ++
              [k4.bytes.getD 0 0, k4.bytes.getD 1 0, k4.bytes.getD 2 0, k4.bytes.getD 3 0]).drop 4,
          kind := .ipv4
        }, ?_, rfl, ?_⟩
        · simp only [parseTheAddress, hTrim, hNotV4, h6, List.isEmpty]
          have hPrefEq : ((theIpv4MappedPrefixBytes ++ [k4.bytes.getD 0 0, k4.bytes.getD 1 0,
              k4.bytes.getD 2 0, k4.bytes.getD 3 0]).take 12 == theIpv4MappedPrefixBytes) = true := by
            simp only [theIpv4MappedPrefixBytes]
            simp
          rw [hPrefEq]
          simp [theIpv4MappedPrefixBytes]
        · obtain ⟨hk4, hlen4, _⟩ := parseTheIpv4TextIntoTheKey_props hv4
          have hk4Take : k4.bytes.take 4 =
              [k4.bytes.getD 0 0, k4.bytes.getD 1 0, k4.bytes.getD 2 0, k4.bytes.getD 3 0] := by
            cases hB : k4.bytes with
            | nil => simp [hB] at hlen4
            | cons a0 r0 => cases r0 with
              | nil => simp [hB] at hlen4
              | cons a1 r1 => cases r1 with
                | nil => simp [hB] at hlen4
                | cons a2 r2 => cases r2 with
                  | nil => simp [hB] at hlen4
                  | cons a3 r3 => simp [List.getD]
          simp [addressKeyEq, AddressKind.byteCount, hk4, hk4Take]
  exact ⟨helper 102 (Or.inl rfl), helper 70 (Or.inr rfl)⟩

theorem parseTheAddress_rejects_trailing_space {bs : List UInt8}
    (hNe : bs ≠ []) (hLast : bs.getD (bs.length - 1) 0 = 32) :
    parseTheAddress bs = none := by
  have hTrimLast : ∀ (xs : List UInt8), xs ≠ [] → xs.getD (xs.length - 1) 0 = 32 →
      trimLeftBytes xs isAsciiBlank = [] ∨
      (trimLeftBytes xs isAsciiBlank ≠ [] ∧
        (trimLeftBytes xs isAsciiBlank).getD ((trimLeftBytes xs isAsciiBlank).length - 1) 0 = 32) := by
    intro xs
    induction xs with
    | nil => intro h _; contradiction
    | cons x xs ih =>
        intro _ hL
        simp only [trimLeftBytes]
        by_cases hx : isAsciiBlank x = true
        · simp only [hx, ↓reduceIte]
          cases xs with
          | nil => left; rfl
          | cons y ys => exact ih (by simp) (by simpa [List.getD] using hL)
        · have hxF : isAsciiBlank x = false := Bool.eq_false_iff.mpr hx
          simp only [hxF, Bool.false_eq_true, ↓reduceIte]
          right
          exact ⟨by simp, hL⟩
  simp only [parseTheAddress]
  rcases hTrimLast bs hNe hLast with hEmpty | ⟨hTNe, hTLast⟩
  · simp [hEmpty]
  · have hTIsEmpty : (trimLeftBytes bs isAsciiBlank).isEmpty = false := by
      cases h : trimLeftBytes bs isAsciiBlank with
      | nil => contradiction
      | cons _ _ => rfl
    simp only [hTIsEmpty, Bool.false_eq_true, ↓reduceIte]
    have hV4None : parseTheIpv4TextIntoTheKey (trimLeftBytes bs isAsciiBlank) = none := by
      cases h4 : parseTheIpv4TextIntoTheKey (trimLeftBytes bs isAsciiBlank) with
      | none => rfl
      | some k4 =>
          exfalso
          rw [parseTheIpv4TextIntoTheKey_eq_spec] at h4
          simp only [parseIpv4Spec] at h4
          split at h4
          · rename_i o0 o1 o2 o3 hSplit
            split at h4
            · rename_i hOcts
              simp only [Bool.and_eq_true] at hOcts
              have hLast32 : (32 : UInt8) ∈ trimLeftBytes bs isAsciiBlank := by
                rw [← hTLast]
                have hLt : (trimLeftBytes bs isAsciiBlank).length - 1 < (trimLeftBytes bs isAsciiBlank).length := by
                  cases hT : trimLeftBytes bs isAsciiBlank with
                  | nil => contradiction
                  | cons _ _ => simp
                simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]
                exact List.getElem_mem _
              have hIn : ∃ o ∈ splitOnByte (trimLeftBytes bs isAsciiBlank) 46, (32 : UInt8) ∈ o := by
                have hGen : ∀ (xs curRev : List UInt8), (32 : UInt8) ∈ xs → (32 : UInt8) ∉ curRev →
                    ∃ o ∈ splitOnByteGo xs 46 curRev, (32 : UInt8) ∈ o := by
                  intro xs
                  induction xs with
                  | nil => intro _ hm _; simp at hm
                  | cons x xs ih =>
                      intro curRev hm hNot
                      simp only [splitOnByteGo]
                      by_cases hx : x == 46
                      · have : x = 46 := beq_iff_eq.mp hx; subst this
                        simp only [beq_self_eq_true, ↓reduceIte]
                        rcases List.mem_cons.mp hm with hC | hm'
                        · cases hC
                        · obtain ⟨o, ho, h32⟩ := ih [] hm' (by simp)
                          exact ⟨o, by simp [ho], h32⟩
                      · have hxF : (x == 46) = false := Bool.eq_false_iff.mpr hx
                        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
                        rcases List.mem_cons.mp hm with rfl | hm'
                        · obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (32 :: curRev) 46
                          exact ⟨(32 :: curRev).reverse ++ sfx, by rw [hEq]; simp, List.mem_append_left _ (by simp)⟩
                        · by_cases h32x : x = 32
                          · subst h32x
                            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (32 :: curRev) 46
                            exact ⟨(32 :: curRev).reverse ++ sfx, by rw [hEq]; simp, List.mem_append_left _ (by simp)⟩
                          · exact ih (x :: curRev) hm' (by simp [hNot, Ne.symm h32x])
                exact hGen _ [] hLast32 (by simp)
              obtain ⟨o, hoMem, ho32⟩ := hIn
              rw [hSplit] at hoMem
              have hBad := validIpv4Octet_false_of_non_digit ho32 (by decide)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hoMem
              rcases hoMem with rfl | rfl | rfl | rfl <;> simp_all
            · cases h4
          · cases h4
    have hV6None : parseTheIpv6TextIntoTheKey (trimLeftBytes bs isAsciiBlank) = none := by
      cases h6 : parseTheIpv6TextIntoTheKey (trimLeftBytes bs isAsciiBlank) with
      | none => rfl
      | some k6 =>
          exfalso
          have hSpec := parseTheIpv6TextIntoTheKey_sound_spec h6
          -- In `Ipv6TextSpec`, the last byte of any accepted string is either 58 (if empty rightParts)
          -- or comes from a `validHexGroup` or `parseIpv4Spec`, none of which can end with 32!
          obtain ⟨_, _, headTexts, headVals, tailTexts, tailHexVals, ipv4Tail, hasComp,
            hHLen, hHAll, hTLen, hTAll, hV4, hCond, _⟩ := hSpec
          have hNot32Mem : ∀ (xs : List UInt8), (∀ i, i < xs.length → True) → True := fun _ _ => trivial
          have hHexNot32 : ∀ (ts : List (List UInt8)) (vs : List UInt16),
              ts.length = vs.length →
              (∀ i, i < ts.length → validHexGroup (ts.getD i []) (vs.getD i 0)) →
              ∀ i, i < ts.length → (ts.getD i []).length ≥ 1 ∧
                (ts.getD i []).getD ((ts.getD i []).length - 1) 0 ≠ 32 := by
            intro ts vs _ hAll i hi
            have hv := hAll i hi
            refine ⟨hv.1, ?_⟩
            have hLt : (ts.getD i []).length - 1 < (ts.getD i []).length := by have := hv.1; omega
            have hMem : (ts.getD i []).getD ((ts.getD i []).length - 1) 0 ∈ ts.getD i [] := by
              have hLt' : (ts.getD i []).length - 1 < (ts.getD i []).length := hLt
              generalize hXs : ts.getD i [] = xs at hLt' ⊢
              cases xs with
              | nil => simp at hLt'
              | cons z zs =>
                  have hEq : (z :: zs).getD ((z :: zs).length - 1) 0 = (z :: zs)[(z :: zs).length - 1] := by
                    simp [List.getD]
                  rw [hEq]
                  exact List.getElem_mem _
            have hXd := List.all_eq_true.mp hv.2.2.1 _ hMem
            intro h32; rw [h32] at hXd; simp [isAsciiXdigit] at hXd
          have hV4Not32 : ∀ (v4bs : List UInt8) (v4k : AddressKey),
              parseIpv4Spec v4bs = some v4k →
              v4bs.length ≥ 1 ∧ v4bs.getD (v4bs.length - 1) 0 ≠ 32 := by
            intro v4bs v4k hv4
            rw [← parseTheIpv4TextIntoTheKey_eq_spec] at hv4
            have hDot := parseTheIpv4TextIntoTheKey_mem_46 hv4
            have hLen1 : v4bs.length ≥ 1 := by
              cases v4bs with | nil => simp at hDot | cons _ _ => simp
            refine ⟨hLen1, ?_⟩
            intro h32
            have hLt : v4bs.length - 1 < v4bs.length := by omega
            have hMem32 : (32 : UInt8) ∈ v4bs := by
              rw [← h32]
              simp only [List.getD, List.getElem?_eq_getElem hLt, Option.getD_some]
              exact List.getElem_mem _
            rw [parseTheIpv4TextIntoTheKey_eq_spec] at hv4
            simp only [parseIpv4Spec] at hv4
            split at hv4
            · rename_i o0 o1 o2 o3 hSplit
              split at hv4
              · rename_i hOcts
                simp only [Bool.and_eq_true] at hOcts
                have hGen : ∀ (xs curRev : List UInt8), (32 : UInt8) ∈ xs → (32 : UInt8) ∉ curRev →
                    ∃ o ∈ splitOnByteGo xs 46 curRev, (32 : UInt8) ∈ o := by
                  intro xs
                  induction xs with
                  | nil => intro _ hm _; simp at hm
                  | cons x xs ih =>
                      intro curRev hm hNot
                      simp only [splitOnByteGo]
                      by_cases hx : x == 46
                      · have : x = 46 := beq_iff_eq.mp hx; subst this
                        simp only [beq_self_eq_true, ↓reduceIte]
                        rcases List.mem_cons.mp hm with hC | hm'
                        · cases hC
                        · obtain ⟨o, ho, h32o⟩ := ih [] hm' (by simp)
                          exact ⟨o, by simp [ho], h32o⟩
                      · have hxF : (x == 46) = false := Bool.eq_false_iff.mpr hx
                        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
                        rcases List.mem_cons.mp hm with rfl | hm'
                        · obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (32 :: curRev) 46
                          exact ⟨(32 :: curRev).reverse ++ sfx, by rw [hEq]; simp, List.mem_append_left _ (by simp)⟩
                        · by_cases h32x : x = 32
                          · subst h32x
                            obtain ⟨sfx, _, hEq, _⟩ := splitOnByteGo_head_shape xs (32 :: curRev) 46
                            exact ⟨(32 :: curRev).reverse ++ sfx, by rw [hEq]; simp, List.mem_append_left _ (by simp)⟩
                          · exact ih (x :: curRev) hm' (by simp [hNot, Ne.symm h32x])
                obtain ⟨o, hoMem, ho32⟩ := hGen v4bs [] hMem32 (by simp)
                change o ∈ splitOnByte v4bs 46 at hoMem
                rw [hSplit] at hoMem
                have hBad := validIpv4Octet_false_of_non_digit ho32 (by decide)
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hoMem
                rcases hoMem with rfl | rfl | rfl | rfl <;> simp_all
              · cases hv4
            · cases hv4
          have hAppLast : ∀ (a b : List UInt8), b.length ≥ 1 →
              (a ++ b).getD ((a ++ b).length - 1) 0 = b.getD (b.length - 1) 0 := by
            intro a b hb
            have hIdx : a.length ≤ a.length + b.length - 1 := by omega
            simp only [List.getD, List.length_append, List.getElem?_append_right hIdx]
            have hSub : a.length + b.length - 1 - a.length = b.length - 1 := by omega
            rw [hSub]
          have hJoinLast : ∀ (xs : List (List UInt8)), xs ≠ [] →
              (∀ i, i < xs.length → (xs.getD i []).length ≥ 1 ∧
                (xs.getD i []).getD ((xs.getD i []).length - 1) 0 ≠ 32) →
              (joinColon xs).length ≥ 1 ∧
              (joinColon xs).getD ((joinColon xs).length - 1) 0 ≠ 32 := by
            intro xs hXsNe hAll
            induction xs with
            | nil => contradiction
            | cons y ys ih =>
                cases ys with
                | nil => simpa [joinColon, List.getD] using hAll 0 (by simp)
                | cons z zs =>
                    have ih' := ih (by simp) (fun i hi => by
                      simpa [List.getD] using hAll (i + 1) (by simp at hi ⊢; omega))
                    simp only [joinColon]
                    have hStep := hAppLast (y ++ [58]) (joinColon (z :: zs)) ih'.1
                    exact ⟨by simp; omega, by rw [hStep]; exact ih'.2⟩
          rcases hV : ipv4Tail with _ | ⟨v4bs, v4k⟩
          · rw [hV] at hCond hV4
            cases hasComp
            · simp only [Bool.false_eq_true, ↓reduceIte] at hCond
              obtain ⟨hSum, hTnil, hBsEq⟩ := hCond
              rw [hTnil] at hSum
              simp only [List.append_nil] at hBsEq
              have hHNe : headTexts ≠ [] := by
                intro hE; subst hE; simp at hHLen hSum
                omega
              have hLastNot := (hJoinLast headTexts hHNe (hHexNot32 headTexts headVals hHLen hHAll)).2
              rw [← hBsEq] at hLastNot
              exact hLastNot hTLast
            · simp only [↓reduceIte] at hCond
              obtain ⟨_, hBsEq⟩ := hCond
              simp only [List.append_nil] at hBsEq
              cases hT : tailTexts.isEmpty with
              | true =>
                  have hTNil : tailTexts = [] := List.isEmpty_iff.mp hT
                  rw [hTNil] at hBsEq
                  simp only [joinColon, List.append_nil] at hBsEq
                  rw [hBsEq] at hTLast
                  have hLenEq : (joinColon headTexts ++ [58, 58]).length - 1 = (joinColon headTexts).length + 1 := by simp
                  rw [hLenEq] at hTLast
                  simp [List.getD] at hTLast
              | false =>
                  have hTNe : tailTexts ≠ [] := fun hE => by subst hE; simp at hT
                  have hJC := hJoinLast tailTexts hTNe (hHexNot32 tailTexts tailHexVals hTLen hTAll)
                  have hAL := hAppLast (joinColon headTexts ++ [58, 58]) (joinColon tailTexts) hJC.1
                  rw [← hBsEq] at hAL
                  rw [← hAL, hTLast] at hJC
                  exact hJC.2 rfl
          · rw [hV] at hCond hV4
            cases hasComp
            · simp only [Bool.false_eq_true, ↓reduceIte] at hCond
              obtain ⟨_, hTnil, hBsEq⟩ := hCond
              have hAllProp : ∀ i, i < (headTexts ++ [v4bs]).length →
                  ((headTexts ++ [v4bs]).getD i []).length ≥ 1 ∧
                  ((headTexts ++ [v4bs]).getD i []).getD (((headTexts ++ [v4bs]).getD i []).length - 1) 0 ≠ 32 := by
                intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hLt : i < headTexts.length
                · have hGet : (headTexts ++ [v4bs]).getD i [] = headTexts.getD i [] := by
                    simp [List.getD, List.getElem?_append_left hLt]
                  rw [hGet]; exact hHexNot32 headTexts headVals hHLen hHAll i hLt
                · have hiEq : i = headTexts.length := by omega
                  subst hiEq
                  have hGet : (headTexts ++ [v4bs]).getD headTexts.length [] = v4bs := by
                    simp [List.getD]
                  rw [hGet]; exact hV4Not32 v4bs v4k hV4
              have hLastNot := (hJoinLast (headTexts ++ [v4bs]) (by simp) hAllProp).2
              rw [← hBsEq] at hLastNot
              exact hLastNot hTLast
            · simp only [↓reduceIte] at hCond
              obtain ⟨_, hBsEq⟩ := hCond
              have hRProp : ∀ i, i < (tailTexts ++ [v4bs]).length →
                  ((tailTexts ++ [v4bs]).getD i []).length ≥ 1 ∧
                  ((tailTexts ++ [v4bs]).getD i []).getD (((tailTexts ++ [v4bs]).getD i []).length - 1) 0 ≠ 32 := by
                intro i hi
                simp only [List.length_append, List.length_singleton] at hi
                by_cases hLt : i < tailTexts.length
                · have hGet : (tailTexts ++ [v4bs]).getD i [] = tailTexts.getD i [] := by
                    simp [List.getD, List.getElem?_append_left hLt]
                  rw [hGet]; exact hHexNot32 tailTexts tailHexVals hTLen hTAll i hLt
                · have hiEq : i = tailTexts.length := by omega
                  subst hiEq
                  have hGet : (tailTexts ++ [v4bs]).getD tailTexts.length [] = v4bs := by
                    simp [List.getD]
                  rw [hGet]; exact hV4Not32 v4bs v4k hV4
              have hJC := hJoinLast (tailTexts ++ [v4bs]) (by simp) hRProp
              have hAL := hAppLast (joinColon headTexts ++ [58, 58]) (joinColon (tailTexts ++ [v4bs])) hJC.1
              rw [← hBsEq] at hAL
              rw [← hAL, hTLast] at hJC
              exact hJC.2 rfl
    simp [hV4None, hV6None]

-- 3E. Public-Unicast Classification Theorems

def checkPow2Go (p : UInt8 → Bool) (base : Nat) : Nat → Bool
  | 0 => p (UInt8.ofNat base)
  | k + 1 => checkPow2Go p base k && checkPow2Go p (base + 2 ^ k) k

theorem checkPow2Go_sound (p : UInt8 → Bool) : ∀ (k base : Nat),
    checkPow2Go p base k = true →
    ∀ j < 2 ^ k, p (UInt8.ofNat (base + j)) = true
  | 0, base, h, j, hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [checkPow2Go] using h
  | k + 1, base, h, j, hj => by
      simp only [checkPow2Go, Bool.and_eq_true] at h
      by_cases hLo : j < 2 ^ k
      · exact checkPow2Go_sound p k base h.1 j hLo
      · have hHi : j - 2 ^ k < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          omega
        have hEq : base + j = (base + 2 ^ k) + (j - 2 ^ k) := by omega
        rw [hEq]
        exact checkPow2Go_sound p k (base + 2 ^ k) h.2 (j - 2 ^ k) hHi

theorem check256_sound {p : UInt8 → Bool} (h : checkPow2Go p 0 8 = true) :
    ∀ b : UInt8, p b = true := by
  intro b
  have hb := checkPow2Go_sound p 8 0 h b.toNat b.toBitVec.isLt
  simpa [UInt8.ofNat_toNat] using hb

theorem u8_land_0xc0_eq_64 (b : UInt8) :
    ((b &&& 0xc0) == 64) = decide (64 ≤ b.toNat ∧ b.toNat ≤ 127) := by
  have hAll : ∀ x : UInt8,
      (((x &&& 0xc0) == 64) == decide (64 ≤ x.toNat ∧ x.toNat ≤ 127)) = true :=
    check256_sound (by decide)
  exact beq_iff_eq.mp (hAll b)

theorem u8_land_0xf0_eq_16 (b : UInt8) :
    ((b &&& 0xf0) == 16) = decide (16 ≤ b.toNat ∧ b.toNat ≤ 31) := by
  have hAll : ∀ x : UInt8,
      (((x &&& 0xf0) == 16) == decide (16 ≤ x.toNat ∧ x.toNat ≤ 31)) = true :=
    check256_sound (by decide)
  exact beq_iff_eq.mp (hAll b)

theorem u8_land_0xff_eq_self (b : UInt8) :
    (b.toNat &&& 0xff) = b.toNat := by
  have hAll : ∀ x : UInt8, ((x.toNat &&& 0xff) == x.toNat) = true :=
    check256_sound (by decide)
  exact beq_iff_eq.mp (hAll b)

theorem u8_land_0xfe_div2 (b : UInt8) :
    ((b.toNat &&& 0xfe) == 0xfc) = (b.toNat / 2 == 126) := by
  have hAll : ∀ x : UInt8, (((x.toNat &&& 0xfe) == 0xfc) == (x.toNat / 2 == 126)) = true :=
    check256_sound (by decide)
  exact beq_iff_eq.mp (hAll b)

theorem u8_land_0xc0_div64 (b : UInt8) :
    ((b.toNat &&& 0xc0) == 0x80) = (b.toNat / 64 == 2) := by
  have hAll : ∀ x : UInt8, (((x.toNat &&& 0xc0) == 0x80) == (x.toNat / 64 == 2)) = true :=
    check256_sound (by decide)
  exact beq_iff_eq.mp (hAll b)

theorem nat_testBit_mul256_add {a b i : Nat} (hb : b < 256) :
    (a * 256 + b).testBit i = (if i < 8 then b.testBit i else a.testBit (i - 8)) := by
  rw [Nat.mul_comm a 256]
  exact Nat.testBit_two_pow_mul_add a (i := 8) hb i

theorem nat_land_mul256 {a0 b0 a1 b1 : Nat} (hb0 : b0 < 256) (hb1 : b1 < 256) :
    (a0 * 256 + b0) &&& (a1 * 256 + b1) = (a0 &&& a1) * 256 + (b0 &&& b1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hL : (a0 * 256 + b0).testBit i = if i < 8 then b0.testBit i else a0.testBit (i - 8) :=
    nat_testBit_mul256_add hb0
  have hR : (a1 * 256 + b1).testBit i = if i < 8 then b1.testBit i else a1.testBit (i - 8) :=
    nat_testBit_mul256_add hb1
  have hbAnd : (b0 &&& b1) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hb0
  have hOut := nat_testBit_mul256_add (a := a0 &&& a1) (b := b0 &&& b1) (i := i) hbAnd
  rw [hL, hR, hOut]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_and]

theorem ipv4_bytes_eq_spec_aux (a b c d : UInt8) :
    (if a == 0 || a ≥ 240 then false
     else if a == 127 then false
     else if a == 10 then false
     else if a == 100 && (b &&& 0xc0) == 64 then false
     else if a == 172 && (b &&& 0xf0) == 16 then false
     else if a == 192 && b == 168 then false
     else if a == 169 && b == 254 then false
     else if a ≥ 224 then false
     else if a == 192 && b == 0 && c == 2 then false
     else if a == 198 && b == 51 && c == 100 then false
     else if a == 203 && b == 0 && c == 113 then false
     else true) =
    isPublicUnicastV4Spec [a, b, c, d] := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  have hVal : bytes4ToNat32 [a, b, c, d] =
      a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
    simp [bytes4ToNat32, List.getD]
  have u8_beq_nat : ∀ (x y : UInt8), (x == y) = (x.toNat == y.toNat) := by
    intro x y
    by_cases h : x.toNat = y.toNat
    · have := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
      simp [this]
    · have hNe : x ≠ y := fun hEq => h (congrArg UInt8.toNat hEq)
      simp [beq_false_of_ne hNe, beq_false_of_ne h]
  have hc0 : (a == 0) = inCidrV4 [a, b, c, d] [0, 0, 0, 0] 8 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 8) = 24 from rfl, show (2 : Nat) ^ 24 = 16777216 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 16777216 = a.toNat := by omega
    rw [hDiv, Nat.zero_mul, Nat.zero_add, Nat.zero_div, u8_beq_nat a 0, UInt8.toNat_zero]
  have hc240 : decide (a ≥ 240) = inCidrV4 [a, b, c, d] [240, 0, 0, 0] 4 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 4) = 28 from rfl, show (2 : Nat) ^ 28 = 268435456 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 268435456 = a.toNat / 16 := by omega
    have hNet : ((240 : UInt8).toNat * 16777216) / 268435456 = 15 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet]
    have hLe : decide (a ≥ 240) = decide (a.toNat ≥ 240) := rfl
    rw [hLe]
    by_cases hG : a.toNat ≥ 240
    · simp [hG, (by omega : a.toNat / 16 = 15)]
    · simp [hG, beq_false_of_ne (by omega : a.toNat / 16 ≠ 15)]
  have hc127 : (a == 127) = inCidrV4 [a, b, c, d] [127, 0, 0, 0] 8 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 8) = 24 from rfl, show (2 : Nat) ^ 24 = 16777216 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 16777216 = a.toNat := by omega
    have hNet : ((127 : UInt8).toNat * 16777216) / 16777216 = 127 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 127]
    rfl
  have hc10 : (a == 10) = inCidrV4 [a, b, c, d] [10, 0, 0, 0] 8 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 8) = 24 from rfl, show (2 : Nat) ^ 24 = 16777216 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 16777216 = a.toNat := by omega
    have hNet : ((10 : UInt8).toNat * 16777216) / 16777216 = 10 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 10]
    rfl
  have hc100 : (a == 100 && (b &&& 0xc0) == 64) = inCidrV4 [a, b, c, d] [100, 64, 0, 0] 10 := by
    rw [u8_land_0xc0_eq_64]
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 10) = 22 from rfl, show (2 : Nat) ^ 22 = 4194304 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 4194304 =
        a.toNat * 4 + b.toNat / 64 := by omega
    have hNet : ((100 : UInt8).toNat * 16777216 + (64 : UInt8).toNat * 65536) / 4194304 = 401 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 100]
    by_cases ha100 : a.toNat = 100 <;> by_cases hbR : 64 ≤ b.toNat ∧ b.toNat ≤ 127
    · simp [ha100, hbR, (by omega : 100 * 4 + b.toNat / 64 = 401)]
    · simp [ha100, hbR, beq_false_of_ne (by omega : 100 * 4 + b.toNat / 64 ≠ 401)]
    · simp [beq_false_of_ne ha100, beq_false_of_ne (by omega : a.toNat * 4 + b.toNat / 64 ≠ 401)]
    · simp [beq_false_of_ne ha100, beq_false_of_ne (by omega : a.toNat * 4 + b.toNat / 64 ≠ 401)]
  have hc172 : (a == 172 && (b &&& 0xf0) == 16) = inCidrV4 [a, b, c, d] [172, 16, 0, 0] 12 := by
    rw [u8_land_0xf0_eq_16]
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 12) = 20 from rfl, show (2 : Nat) ^ 20 = 1048576 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 1048576 =
        a.toNat * 16 + b.toNat / 16 := by omega
    have hNet : ((172 : UInt8).toNat * 16777216 + (16 : UInt8).toNat * 65536) / 1048576 = 2753 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 172]
    by_cases ha172 : a.toNat = 172 <;> by_cases hbR : 16 ≤ b.toNat ∧ b.toNat ≤ 31
    · simp [ha172, hbR, (by omega : 172 * 16 + b.toNat / 16 = 2753)]
    · simp [ha172, hbR, beq_false_of_ne (by omega : 172 * 16 + b.toNat / 16 ≠ 2753)]
    · simp [beq_false_of_ne ha172, beq_false_of_ne (by omega : a.toNat * 16 + b.toNat / 16 ≠ 2753)]
    · simp [beq_false_of_ne ha172, beq_false_of_ne (by omega : a.toNat * 16 + b.toNat / 16 ≠ 2753)]
  have hc192_168 : (a == 192 && b == 168) = inCidrV4 [a, b, c, d] [192, 168, 0, 0] 16 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 16) = 16 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 65536 =
        a.toNat * 256 + b.toNat := by omega
    have hNet : ((192 : UInt8).toNat * 16777216 + (168 : UInt8).toNat * 65536) / 65536 = 49320 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 192, u8_beq_nat b 168]
    by_cases ha192 : a.toNat = 192 <;> by_cases hb168 : b.toNat = 168
    · simp [ha192, hb168]
    · simp [ha192, beq_false_of_ne hb168, beq_false_of_ne (by omega : 192 * 256 + b.toNat ≠ 49320)]
    · simp [beq_false_of_ne ha192, beq_false_of_ne (by omega : a.toNat * 256 + b.toNat ≠ 49320)]
    · simp [beq_false_of_ne ha192, beq_false_of_ne (by omega : a.toNat * 256 + b.toNat ≠ 49320)]
  have hc169_254 : (a == 169 && b == 254) = inCidrV4 [a, b, c, d] [169, 254, 0, 0] 16 := by
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero]
    rw [show (32 - 16) = 16 from rfl, show (2 : Nat) ^ 16 = 65536 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 65536 =
        a.toNat * 256 + b.toNat := by omega
    have hNet : ((169 : UInt8).toNat * 16777216 + (254 : UInt8).toNat * 65536) / 65536 = 43518 := by decide
    rw [hDiv, Nat.zero_mul, Nat.add_zero, hNet, u8_beq_nat a 169, u8_beq_nat b 254]
    by_cases ha169 : a.toNat = 169 <;> by_cases hb254 : b.toNat = 254
    · simp [ha169, hb254]
    · simp [ha169, beq_false_of_ne hb254, beq_false_of_ne (by omega : 169 * 256 + b.toNat ≠ 43518)]
    · simp [beq_false_of_ne ha169, beq_false_of_ne (by omega : a.toNat * 256 + b.toNat ≠ 43518)]
    · simp [beq_false_of_ne ha169, beq_false_of_ne (by omega : a.toNat * 256 + b.toNat ≠ 43518)]
  have hc224 : decide (a ≥ 224) = (inCidrV4 [a, b, c, d] [224, 0, 0, 0] 4 || inCidrV4 [a, b, c, d] [240, 0, 0, 0] 4) := by
    have hNet224 : bytes4ToNat32 [224, 0, 0, 0] / 2 ^ (32 - 4) = 14 := by decide
    have hNet240 : bytes4ToNat32 [240, 0, 0, 0] / 2 ^ (32 - 4) = 15 := by decide
    simp only [inCidrV4, hNet224, hNet240]
    rw [hVal, show (32 - 4) = 28 from rfl, show (2 : Nat) ^ 28 = 268435456 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 268435456 = a.toNat / 16 := by omega
    rw [hDiv]
    have hLe : decide (a ≥ 224) = decide (a.toNat ≥ 224) := rfl
    rw [hLe]
    by_cases hG : a.toNat ≥ 224
    · have hCases : a.toNat / 16 = 14 ∨ a.toNat / 16 = 15 := by omega
      rcases hCases with h | h <;> simp [hG, h]
    · simp [hG, beq_false_of_ne (by omega : a.toNat / 16 ≠ 14),
        beq_false_of_ne (by omega : a.toNat / 16 ≠ 15)]
  have hcDoc : ∀ (c0 c1 c2 : UInt8),
      (a == c0 && b == c1 && c == c2) = inCidrV4 [a, b, c, d] [c0, c1, c2, 0] 24 := by
    intro c0 c1 c2
    have hc0t : c0.toNat < 256 := c0.toBitVec.isLt
    have hc1t : c1.toNat < 256 := c1.toBitVec.isLt
    have hc2t : c2.toNat < 256 := c2.toBitVec.isLt
    simp only [inCidrV4, bytes4ToNat32, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, UInt8.toNat_zero, Nat.add_zero]
    rw [show (32 - 24) = 8 from rfl, show (2 : Nat) ^ 8 = 256 from rfl]
    have hDiv : (a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat) / 256 =
        a.toNat * 65536 + b.toNat * 256 + c.toNat := by
      have hFact : a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat =
          (a.toNat * 65536 + b.toNat * 256 + c.toNat) * 256 + d.toNat := by omega
      rw [hFact, Nat.mul_comm _ 256, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, Nat.add_zero]
    have hDivC : (c0.toNat * 16777216 + c1.toNat * 65536 + c2.toNat * 256) / 256 =
        c0.toNat * 65536 + c1.toNat * 256 + c2.toNat := by
      have hFact : c0.toNat * 16777216 + c1.toNat * 65536 + c2.toNat * 256 =
          (c0.toNat * 65536 + c1.toNat * 256 + c2.toNat) * 256 := by omega
      rw [hFact, Nat.mul_div_cancel _ (by omega)]
    rw [hDiv, hDivC, u8_beq_nat a c0, u8_beq_nat b c1, u8_beq_nat c c2]
    have hTriple : ∀ (x0 x1 x2 y0 y1 y2 : Nat), x1 < 256 → x2 < 256 → y1 < 256 → y2 < 256 →
        (x0 == y0 && x1 == y1 && x2 == y2) =
        (x0 * 65536 + x1 * 256 + x2 == y0 * 65536 + y1 * 256 + y2) := by
      intro x0 x1 x2 y0 y1 y2 hx1 hx2 hy1 hy2
      by_cases h0 : x0 = y0 <;> by_cases h1 : x1 = y1 <;> by_cases h2 : x2 = y2
      · simp [h0, h1, h2]
      · simp [h0, h1, beq_false_of_ne h2, beq_false_of_ne (by omega :
          y0 * 65536 + y1 * 256 + x2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [h0, beq_false_of_ne h1, h2, beq_false_of_ne (by omega :
          y0 * 65536 + x1 * 256 + y2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne (by omega :
          y0 * 65536 + x1 * 256 + x2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [beq_false_of_ne h0, h1, h2, beq_false_of_ne (by omega :
          x0 * 65536 + y1 * 256 + y2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [beq_false_of_ne h0, h1, beq_false_of_ne h2, beq_false_of_ne (by omega :
          x0 * 65536 + y1 * 256 + x2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [beq_false_of_ne h0, beq_false_of_ne h1, h2, beq_false_of_ne (by omega :
          x0 * 65536 + x1 * 256 + y2 ≠ y0 * 65536 + y1 * 256 + y2)]
      · simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne (by omega :
          x0 * 65536 + x1 * 256 + x2 ≠ y0 * 65536 + y1 * 256 + y2)]
    exact hTriple a.toNat b.toNat c.toNat c0.toNat c1.toNat c2.toNat hb hc hc1t hc2t
  have hc192_0_2 := hcDoc 192 0 2
  have hc198_51_100 := hcDoc 198 51 100
  have hc203_0_113 := hcDoc 203 0 113
  simp only [isPublicUnicastV4Spec]
  rw [hc0, hc240, hc127, hc10, hc100, hc172, hc192_168, hc169_254, hc192_0_2, hc198_51_100, hc203_0_113]
  have hIf224 : (if a ≥ 224 then false else
      if inCidrV4 [a, b, c, d] [192, 0, 2, 0] 24 = true then false
      else if inCidrV4 [a, b, c, d] [198, 51, 100, 0] 24 = true then false
      else if inCidrV4 [a, b, c, d] [203, 0, 113, 0] 24 = true then false else true) =
      (if (inCidrV4 [a, b, c, d] [224, 0, 0, 0] 4 || inCidrV4 [a, b, c, d] [240, 0, 0, 0] 4) = true then false
      else if inCidrV4 [a, b, c, d] [192, 0, 2, 0] 24 = true then false
      else if inCidrV4 [a, b, c, d] [198, 51, 100, 0] 24 = true then false
      else if inCidrV4 [a, b, c, d] [203, 0, 113, 0] 24 = true then false else true) := by
    have hEq224 : decide (a ≥ 224) = (inCidrV4 [a, b, c, d] [224, 0, 0, 0] 4 || inCidrV4 [a, b, c, d] [240, 0, 0, 0] 4) := hc224
    by_cases hG : a ≥ 224
    · have hD : decide (a ≥ 224) = true := decide_eq_true hG
      rw [hD] at hEq224
      simp [hG, ← hEq224]
    · have hD : decide (a ≥ 224) = false := decide_eq_false hG
      rw [hD] at hEq224
      simp [hG, ← hEq224]
  rw [hIf224]
  have hChain : ∀ (x : Bool) (y : Bool), (if x = true then false else y) = (!x && y) := by
    intro x y; cases x <;> simp
  simp only [hChain, Bool.not_or, Bool.and_true]
  generalize inCidrV4 [a, b, c, d] [0, 0, 0, 0] 8 = x0
  generalize inCidrV4 [a, b, c, d] [240, 0, 0, 0] 4 = x240
  generalize inCidrV4 [a, b, c, d] [127, 0, 0, 0] 8 = x127
  generalize inCidrV4 [a, b, c, d] [10, 0, 0, 0] 8 = x10
  generalize inCidrV4 [a, b, c, d] [100, 64, 0, 0] 10 = x100
  generalize inCidrV4 [a, b, c, d] [172, 16, 0, 0] 12 = x172
  generalize inCidrV4 [a, b, c, d] [192, 168, 0, 0] 16 = x192168
  generalize inCidrV4 [a, b, c, d] [169, 254, 0, 0] 16 = x169254
  generalize inCidrV4 [a, b, c, d] [224, 0, 0, 0] 4 = x224
  generalize inCidrV4 [a, b, c, d] [192, 0, 2, 0] 24 = x19202
  generalize inCidrV4 [a, b, c, d] [198, 51, 100, 0] 24 = x198
  generalize inCidrV4 [a, b, c, d] [203, 0, 113, 0] 24 = x203
  cases x0 <;> simp
  cases x240 <;> simp
  cases x127 <;> simp
  cases x10 <;> simp
  cases x100 <;> simp
  cases x172 <;> simp
  cases x192168 <;> simp
  cases x169254 <;> simp
  cases x224 <;> simp
  cases x19202 <;> simp

theorem checkIfTheIpv4IsPublicUnicast_eq_spec (bs : List UInt8) :
    checkIfTheIpv4IsPublicUnicast bs = isPublicUnicastV4Spec bs := by
  have hAux := ipv4_bytes_eq_spec_aux (bs.getD 0 0) (bs.getD 1 0) (bs.getD 2 0) (bs.getD 3 0)
  have hCidr : ∀ net p, inCidrV4 bs net p = inCidrV4 [bs.getD 0 0, bs.getD 1 0, bs.getD 2 0, bs.getD 3 0] net p := by
    intro net p
    simp [inCidrV4, bytes4ToNat32, List.getD]
  simp only [isPublicUnicastV4Spec, hCidr] at hAux ⊢
  exact hAux

theorem checkIfTheIpv4IsPublicUnicast_cgnat_100_64 (b1 b2 b3 : UInt8) :
    (64 ≤ b1.toNat ∧ b1.toNat ≤ 127 →
      checkIfTheIpv4IsPublicUnicast [100, b1, b2, b3] = false) ∧
    (b1.toNat = 63 ∨ b1.toNat = 128 →
      checkIfTheIpv4IsPublicUnicast [100, b1, b2, b3] = true) := by
  constructor
  · intro ⟨hLo, hHi⟩
    simp only [checkIfTheIpv4IsPublicUnicast, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, u8_land_0xc0_eq_64]
    have hb1 : decide (64 ≤ b1.toNat ∧ b1.toNat ≤ 127) = true := decide_eq_true ⟨hLo, hHi⟩
    simp [hb1]
  · intro hOut
    have hb1 : b1 = UInt8.ofNat 63 ∨ b1 = UInt8.ofNat 128 := by
      rcases hOut with h | h
      · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [h]))
      · right; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simp [h]))
    rcases hb1 with rfl | rfl <;> simp [checkIfTheIpv4IsPublicUnicast]

theorem checkIfTheIpv4IsPublicUnicast_special_blocks :
    (∀ b1 b2 b3, checkIfTheIpv4IsPublicUnicast [10, b1, b2, b3] = false) ∧
    (∀ b1 b2 b3, checkIfTheIpv4IsPublicUnicast [127, b1, b2, b3] = false) ∧
    (∀ b2 b3, checkIfTheIpv4IsPublicUnicast [169, 254, b2, b3] = false) ∧
    (∀ b2 b3, checkIfTheIpv4IsPublicUnicast [192, 168, b2, b3] = false) ∧
    (∀ b3, checkIfTheIpv4IsPublicUnicast [203, 0, 113, b3] = false) ∧
    checkIfTheIpv4IsPublicUnicast [198, 18, 0, 1] = true ∧
    checkIfTheIpv4IsPublicUnicast [192, 0, 0, 1] = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro b1 b2 b3; simp [checkIfTheIpv4IsPublicUnicast]
  · intro b1 b2 b3; simp [checkIfTheIpv4IsPublicUnicast]
  · intro b2 b3; simp [checkIfTheIpv4IsPublicUnicast]
  · intro b2 b3; simp [checkIfTheIpv4IsPublicUnicast]
  · intro b3; simp [checkIfTheIpv4IsPublicUnicast]

theorem bytes16ToNat128Go_lt : ∀ (n : Nat) (bs : List UInt8),
    bytes16ToNat128Go bs n < 256 ^ n
  | 0, bs => by cases bs <;> simp [bytes16ToNat128Go]
  | n + 1, [] => by simp [bytes16ToNat128Go]; exact Nat.pow_pos (by omega)
  | n + 1, b :: bs => by
      simp only [bytes16ToNat128Go]
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hRest := bytes16ToNat128Go_lt n bs
      have hMul : b.toNat * 256 ^ n + bytes16ToNat128Go bs n < (b.toNat + 1) * 256 ^ n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hStep : (b.toNat + 1) * 256 ^ n ≤ 256 * 256 ^ n := Nat.mul_le_mul_right _ hb
      have hPow : 256 * 256 ^ n = 256 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

theorem ipv6_head4_divs (a b c d : UInt8) (r : Nat) (hr : r < 256 ^ 12) :
    let v := a.toNat * 256 ^ 15 + b.toNat * 256 ^ 14 + c.toNat * 256 ^ 13 + d.toNat * 256 ^ 12 + r
    v / 2 ^ 112 = a.toNat * 256 + b.toNat ∧
    v / 2 ^ 120 = a.toNat ∧
    v / 2 ^ 118 = a.toNat * 4 + b.toNat / 64 ∧
    v / 2 ^ 121 = a.toNat / 2 ∧
    v / 2 ^ 96 = a.toNat * 16777216 + b.toNat * 65536 + c.toNat * 256 + d.toNat := by
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  have hc : c.toNat < 256 := c.toBitVec.isLt
  have hd : d.toNat < 256 := d.toBitVec.isLt
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem checkIfTheIpv6IsPublicUnicast_eq_spec {bs : List UInt8} (hLen : bs.length = 16) :
    checkIfTheIpv6IsPublicUnicast bs = isPublicUnicastV6Spec bs := by
  rcases hBs : bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [hBs] at hLen
  · simp [hBs] at hLen
  · simp [hBs] at hLen
  · simp [hBs] at hLen
  · simp [hBs] at hLen
    let r := bytes16ToNat128Go rest 12
    have hr : r < 256 ^ 12 := bytes16ToNat128Go_lt 12 rest
    have hVal : bytes16ToNat128 (b0 :: b1 :: b2 :: b3 :: rest) =
        b0.toNat * 256 ^ 15 + b1.toNat * 256 ^ 14 + b2.toNat * 256 ^ 13 + b3.toNat * 256 ^ 12 + r := by
      simp [bytes16ToNat128, bytes16ToNat128Go, r]
      omega
    obtain ⟨hD112, hD120, hD118, hD121, hD96⟩ := ipv6_head4_divs b0 b1 b2 b3 r hr
    have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
    have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
    have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
    have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
    have hS0 : readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 = b0.toNat * 256 + b1.toNat := by
      simp [readSegment16BE, List.getD]
    have hS1 : readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 1 = b2.toNat * 256 + b3.toNat := by
      simp [readSegment16BE, List.getD]
    have hC0 : (readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 == 0) =
        inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (List.replicate 16 0) 16 := by
      simp only [inCidrV6, hVal, hS0]
      rw [show 128 - 16 = 112 from rfl, hD112]
      have hNet0 : bytes16ToNat128 (List.replicate 16 0) / 2 ^ 112 = 0 := by decide
      rw [hNet0]
    have hC1 : ((readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xff00) == 0xff00) =
        inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xff :: List.replicate 15 0) 8 := by
      have hL : (readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xff00) = b0.toNat * 256 := by
        rw [hS0, show (0xff00 : Nat) = 0xff * 256 + 0 from by decide, nat_land_mul256 hb1 (by decide)]
        simp [Nat.and_zero, u8_land_0xff_eq_self]
      rw [hL]
      simp only [inCidrV6, hVal]
      rw [show 128 - 8 = 120 from rfl, hD120]
      have hNet1 : bytes16ToNat128 (0xff :: List.replicate 15 0) / 2 ^ 120 = 0xff := by decide
      rw [hNet1]
      by_cases hE : b0.toNat = 0xff
      · simp [hE]
      · simp [beq_false_of_ne (by omega : b0.toNat * 256 ≠ 0xff00), beq_false_of_ne hE]
    have hC2 : ((readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xffc0) == 0xfe80) =
        inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xfe :: 0x80 :: List.replicate 14 0) 10 := by
      have hL : (readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xffc0) =
          b0.toNat * 256 + (b1.toNat &&& 0xc0) := by
        rw [hS0, show (0xffc0 : Nat) = 0xff * 256 + 0xc0 from by decide, nat_land_mul256 hb1 (by decide),
          u8_land_0xff_eq_self]
      rw [hL]
      simp only [inCidrV6, hVal]
      rw [show 128 - 10 = 118 from rfl, hD118]
      have hNet2 : bytes16ToNat128 (0xfe :: 0x80 :: List.replicate 14 0) / 2 ^ 118 = 0xfe * 4 + 2 := by decide
      rw [hNet2]
      have hB1Lt256 : (b1.toNat &&& 0xc0) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hb1
      have hEqSplit : (b0.toNat * 256 + (b1.toNat &&& 0xc0) == 0xfe80) =
          (b0.toNat == 0xfe && (b1.toNat &&& 0xc0) == 0x80) := by
        by_cases h0 : b0.toNat = 0xfe <;> by_cases h1 : (b1.toNat &&& 0xc0) = 0x80
        · simp [h0, h1]
        · simp [h0, beq_false_of_ne h1, beq_false_of_ne (by omega : 0xfe * 256 + (b1.toNat &&& 0xc0) ≠ 0xfe80)]
        · simp [beq_false_of_ne h0, beq_false_of_ne (by omega : b0.toNat * 256 + (b1.toNat &&& 0xc0) ≠ 0xfe80)]
        · simp [beq_false_of_ne h0, beq_false_of_ne (by omega : b0.toNat * 256 + (b1.toNat &&& 0xc0) ≠ 0xfe80)]
      rw [hEqSplit, u8_land_0xc0_div64]
      by_cases h0 : b0.toNat = 0xfe <;> by_cases h1 : b1.toNat / 64 = 2
      · simp [h0, h1]
      · simp [h0, beq_false_of_ne h1, beq_false_of_ne (by omega : 0xfe * 4 + b1.toNat / 64 ≠ 0xfe * 4 + 2)]
      · simp [beq_false_of_ne h0, beq_false_of_ne (by omega : b0.toNat * 4 + b1.toNat / 64 ≠ 0xfe * 4 + 2)]
      · simp [beq_false_of_ne h0, beq_false_of_ne (by omega : b0.toNat * 4 + b1.toNat / 64 ≠ 0xfe * 4 + 2)]
    have hC3 : ((readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xfe00) == 0xfc00) =
        inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xfc :: List.replicate 15 0) 7 := by
      have hL : (readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 &&& 0xfe00) =
          (b0.toNat &&& 0xfe) * 256 := by
        rw [hS0, show (0xfe00 : Nat) = 0xfe * 256 + 0 from by decide, nat_land_mul256 hb1 (by decide)]
        simp [Nat.and_zero]
      rw [hL]
      simp only [inCidrV6, hVal]
      rw [show 128 - 7 = 121 from rfl, hD121]
      have hNet3 : bytes16ToNat128 (0xfc :: List.replicate 15 0) / 2 ^ 121 = 126 := by decide
      rw [hNet3]
      have hEqSplit : ((b0.toNat &&& 0xfe) * 256 == 0xfc00) = ((b0.toNat &&& 0xfe) == 0xfc) := by
        by_cases h : (b0.toNat &&& 0xfe) = 0xfc
        · simp [h]
        · simp [beq_false_of_ne h, beq_false_of_ne (by omega : (b0.toNat &&& 0xfe) * 256 ≠ 0xfc00)]
      rw [hEqSplit, u8_land_0xfe_div2]
    have hC4 : (readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 0 == 0x2001 &&
          readSegment16BE (b0 :: b1 :: b2 :: b3 :: rest) 1 == 0x0db8) =
        inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0x20 :: 0x01 :: 0x0d :: 0xb8 :: List.replicate 12 0) 32 := by
      simp only [inCidrV6, hVal, hS0, hS1]
      rw [show 128 - 32 = 96 from rfl, hD96]
      have hNet4 : bytes16ToNat128 (0x20 :: 0x01 :: 0x0d :: 0xb8 :: List.replicate 12 0) / 2 ^ 96 =
          0x2001 * 65536 + 0x0db8 := by decide
      rw [hNet4]
      have hPairEq : ∀ (x0 x1 : Nat), x1 < 65536 →
          (x0 * 65536 + x1 == 0x2001 * 65536 + 0x0db8) = (x0 == 0x2001 && x1 == 0x0db8) := by
        intro x0 x1 hx1
        by_cases h0 : x0 = 0x2001 <;> by_cases h1 : x1 = 0x0db8
        · simp [h0, h1]
        · simp [h0, beq_false_of_ne h1, beq_false_of_ne (by omega : 0x2001 * 65536 + x1 ≠ 0x2001 * 65536 + 0x0db8)]
        · have hNe : x0 * 65536 + x1 ≠ 0x2001 * 65536 + 0x0db8 := by
            intro hEq
            have hD : (x0 * 65536 + x1) / 65536 = (0x2001 * 65536 + 0x0db8) / 65536 := congrArg (· / 65536) hEq
            rw [Nat.mul_comm x0 65536, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx1, Nat.add_zero] at hD
            rw [show (0x2001 * 65536 + 0x0db8) / 65536 = 0x2001 from by decide] at hD
            exact h0 hD
          simp [beq_false_of_ne h0, beq_false_of_ne hNe]
        · have hNe : x0 * 65536 + x1 ≠ 0x2001 * 65536 + 0x0db8 := by
            intro hEq
            have hD : (x0 * 65536 + x1) / 65536 = (0x2001 * 65536 + 0x0db8) / 65536 := congrArg (· / 65536) hEq
            rw [Nat.mul_comm x0 65536, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx1, Nat.add_zero] at hD
            rw [show (0x2001 * 65536 + 0x0db8) / 65536 = 0x2001 from by decide] at hD
            exact h0 hD
          simp [beq_false_of_ne h0, beq_false_of_ne hNe]
      have hFact : b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat =
          (b0.toNat * 256 + b1.toNat) * 65536 + (b2.toNat * 256 + b3.toNat) := by omega
      rw [hFact, hPairEq (b0.toNat * 256 + b1.toNat) (b2.toNat * 256 + b3.toNat) (by omega)]
    simp only [checkIfTheIpv6IsPublicUnicast, isPublicUnicastV6Spec]
    rw [hC0, hC1, hC2, hC3, hC4]
    have hChain : ∀ (x y : Bool), (if x = true then false else y) = (!x && y) := by
      intro x y; cases x <;> simp
    simp only [hChain, Bool.not_or, Bool.and_true]
    generalize inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (List.replicate 16 0) 16 = v0
    generalize inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xff :: List.replicate 15 0) 8 = v1
    generalize inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xfe :: 0x80 :: List.replicate 14 0) 10 = v2
    generalize inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0xfc :: List.replicate 15 0) 7 = v3
    generalize inCidrV6 (b0 :: b1 :: b2 :: b3 :: rest) (0x20 :: 0x01 :: 0x0d :: 0xb8 :: List.replicate 12 0) 32 = v4
    cases v0 <;> simp
    cases v1 <;> simp
    cases v2 <;> simp

theorem checkIfTheAddressIsPublicUnicast_empty_zero_false :
    checkIfTheAddressIsPublicUnicast emptyAddressKey = false := by
  decide

theorem checkIfTheAddressIsPublicUnicast_empty_always_false (bs : List UInt8) :
    checkIfTheAddressIsPublicUnicast { bytes := bs, kind := .empty } = false := by
  simp [checkIfTheAddressIsPublicUnicast]

theorem checkIfTheIpv4AndIpv6_omitted_rfc6890_blocks :
    checkIfTheIpv4IsPublicUnicast [198, 18, 0, 1] = true ∧
    checkIfTheIpv4IsPublicUnicast [198, 19, 255, 254] = true ∧
    checkIfTheIpv4IsPublicUnicast [192, 0, 0, 1] = true ∧
    checkIfTheIpv6IsPublicUnicast (0x20 :: 0x02 :: List.replicate 14 0 ++ [1]) = true ∧
    checkIfTheIpv6IsPublicUnicast (0x20 :: 0x01 :: 0x00 :: 0x00 :: List.replicate 11 0 ++ [1]) = true ∧
    checkIfTheIpv6IsPublicUnicast (0xfe :: 0xc0 :: List.replicate 13 0 ++ [1]) = true ∧
    checkIfTheIpv6IsPublicUnicast (0x12 :: 0x34 :: List.replicate 13 0 ++ [1]) = true := by
  decide

theorem checkIfTheIpv6IsPublicUnicast_reserved_and_gaps :
    checkIfTheIpv6IsPublicUnicast (List.replicate 16 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (List.replicate 15 0 ++ [1]) = false ∧
    checkIfTheIpv6IsPublicUnicast (0xff :: List.replicate 15 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (0xfe :: 0x80 :: List.replicate 14 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (0xfc :: List.replicate 15 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (0xfd :: List.replicate 15 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (0x20 :: 0x01 :: 0x0d :: 0xb8 :: List.replicate 12 0) = false ∧
    checkIfTheIpv6IsPublicUnicast (0x12 :: 0x34 :: List.replicate 14 0) = true ∧
    checkIfTheIpv6IsPublicUnicast (0xfe :: 0xc0 :: List.replicate 14 0) = true := by
  decide

theorem checkIfTheAddressIsPublicUnicast_mapped_ipv4_rejects_private
    {v4 : List UInt8} {k4 km : AddressKey}
    (hv4 : parseTheIpv4TextIntoTheKey v4 = some k4)
    (hMap : parseTheAddress ([58, 58, 102, 102, 102, 102, 58] ++ v4) = some km)
    (hPriv : isPublicUnicastV4Spec k4.bytes = false) :
    checkIfTheAddressIsPublicUnicast km = false := by
  obtain ⟨⟨km', hParse', hk', heq'⟩, _⟩ := parseTheAddress_ipv4_mapped_folds hv4
  rw [hParse'] at hMap
  injection hMap with hKmEq
  subst hKmEq
  obtain ⟨hk4, _, _⟩ := parseTheIpv4TextIntoTheKey_props hv4
  have hBytesEq : km'.bytes.take 4 = k4.bytes.take 4 := by
    simp only [addressKeyEq, hk', hk4, AddressKind.byteCount] at heq'
    exact beq_iff_eq.mp (by simpa using heq')
  have hB0 : km'.bytes.getD 0 0 = k4.bytes.getD 0 0 := by
    have := congrArg (fun xs => xs.getD 0 0) hBytesEq
    simpa [List.getD] using this
  have hB1 : km'.bytes.getD 1 0 = k4.bytes.getD 1 0 := by
    have := congrArg (fun xs => xs.getD 1 0) hBytesEq
    simpa [List.getD] using this
  have hB2 : km'.bytes.getD 2 0 = k4.bytes.getD 2 0 := by
    have := congrArg (fun xs => xs.getD 2 0) hBytesEq
    simpa [List.getD] using this
  have hIg : checkIfTheIpv4IsPublicUnicast km'.bytes = checkIfTheIpv4IsPublicUnicast k4.bytes := by
    simp only [checkIfTheIpv4IsPublicUnicast, hB0, hB1, hB2]
  simp only [checkIfTheAddressIsPublicUnicast, hk', hIg, checkIfTheIpv4IsPublicUnicast_eq_spec]
  exact hPriv

-- 3F. Trusted-Proxy CIDR Parsing & Matching Theorems

theorem firstByteIndex_not_mem {bs : List UInt8} {c : UInt8} :
    firstByteIndex bs c = none ↔ c ∉ bs := by
  induction bs with
  | nil => simp [firstByteIndex]
  | cons b rest ih =>
      simp only [firstByteIndex, List.mem_cons]
      by_cases h : b == c
      · have heq := beq_iff_eq.mp h; subst heq; simp
      · have hf : (b == c) = false := Bool.eq_false_iff.mpr h
        have hne : c ≠ b := fun heq => h (beq_iff_eq.mpr heq.symm)
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases hRec : firstByteIndex rest c with
        | none =>
            have hn : c ∉ rest := ih.mp hRec
            simp [hne, hn]
        | some idx =>
            have hm : ¬ (c ∉ rest) := fun hn => by simp [ih.mpr hn] at hRec
            simp [hne, hm]

theorem firstByteIndex_split {bs : List UInt8} {c : UInt8} {idx : Nat}
    (h : firstByteIndex bs c = some idx) :
    idx < bs.length ∧ bs.getD idx 0 = c ∧
    bs.take idx = bs.take idx ∧
    bs = bs.take idx ++ c :: bs.drop (idx + 1) := by
  induction bs generalizing idx with
  | nil => simp [firstByteIndex] at h
  | cons b rest ih =>
      simp only [firstByteIndex] at h
      by_cases hbc : b == c
      · simp only [hbc, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hb : b = c := beq_iff_eq.mp hbc
        subst hb
        exact ⟨by simp, by simp [List.getD], rfl, by simp⟩
      · have hbcF : (b == c) = false := Bool.eq_false_iff.mpr hbc
        simp only [hbcF, Bool.false_eq_true, ↓reduceIte] at h
        cases hRec : firstByteIndex rest c with
        | none => simp [hRec] at h
        | some idx' =>
            simp only [hRec, Option.some.injEq] at h
            subst h
            have ih' := ih hRec
            refine ⟨by simp; omega, by simpa [List.getD] using ih'.2.1, rfl, ?_⟩
            simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
            congr 1
            exact ih'.2.2.2

theorem readOneTrustedProxyEntry_bounds {entry : List UInt8} {e : TrustedProxyEntry}
    (h : readOneTrustedProxyEntry entry = some e) :
    e.kind ≠ .empty ∧ e.bytes.length = 16 ∧ e.prefixBitCount ≤ e.kind.bitCount := by
  simp only [readOneTrustedProxyEntry] at h
  rcases hPre : (match firstByteIndex entry 47 with
    | none => (entry, some none)
    | some slashIdx =>
        let addr := entry.take slashIdx
        let pfx := entry.drop (slashIdx + 1)
        if pfx.isEmpty then (addr, none)
        else
          match readTheWholeNumberFromTheTextSpan pfx with
          | none => (addr, none)
          | some n =>
              if n < 0 || n > 128 then (addr, none)
              else (addr, some (some n.toNat))) with ⟨addrPart, prefixOpt⟩
  rw [hPre] at h
  simp only at h
  cases prefixOpt with
  | none => simp at h
  | some pOpt =>
      simp only at h
      cases hAddr : parseTheAddress addrPart with
      | none => simp [hAddr] at h
      | some pk =>
          simp only [hAddr] at h
          split at h
          · simp at h
          · simp only [Option.some.injEq] at h
            subst h
            have hAddrProps := parseTheAddress_props hAddr
            rename_i hNotGt
            exact ⟨hAddrProps.1, hAddrProps.2, Nat.le_of_not_lt (fun hlt => hNotGt hlt)⟩

theorem readOneTrustedProxyEntry_no_slash_exact {entry : List UInt8} {k : AddressKey}
    (hNoSlash : (47 : UInt8) ∉ entry) (hAddr : parseTheAddress entry = some k) :
    readOneTrustedProxyEntry entry =
      some { bytes := k.bytes, kind := k.kind, prefixBitCount := k.kind.bitCount } := by
  have hIdx : firstByteIndex entry 47 = none := firstByteIndex_not_mem.mpr hNoSlash
  simp [readOneTrustedProxyEntry, hIdx, hAddr]

theorem readOneTrustedProxyEntry_adversarial_and_gaps :
    readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 51, 51] = none ∧
    readOneTrustedProxyEntry [50, 48, 48, 49, 58, 100, 98, 56, 58, 58, 47, 49, 50, 57] = none ∧
    readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 45, 49] = none ∧
    readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47] = none ∧
    readOneTrustedProxyEntry [58, 58, 102, 102, 102, 102, 58, 50, 48, 51, 46, 48, 46, 49, 49, 51, 46, 48, 47, 49, 50, 48] = none ∧
    (∃ e, readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 43, 50, 52] = some e ∧
      e.kind = .ipv4 ∧ e.prefixBitCount = 24) := by
  have h1 : readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 51, 51] = none := by decide
  have h2 : readOneTrustedProxyEntry [50, 48, 48, 49, 58, 100, 98, 56, 58, 58, 47, 49, 50, 57] = none := by decide
  have h3 : readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 45, 49] = none := by decide
  have h4 : readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47] = none := by decide
  have hV4_203 : parseTheIpv4TextIntoTheKey [50, 48, 51, 46, 48, 46, 49, 49, 51, 46, 48] =
      some { bytes := [203, 0, 113, 0] ++ List.replicate 12 0, kind := .ipv4 } := by
    rw [parseTheIpv4TextIntoTheKey_eq_spec]
    decide
  have hMap := (parseTheAddress_ipv4_mapped_folds hV4_203).1
  have hSlash : firstByteIndex
      [58, 58, 102, 102, 102, 102, 58, 50, 48, 51, 46, 48, 46, 49, 49, 51, 46, 48, 47, 49, 50, 48] 47 =
      some 18 := by decide
  have hNum : readTheWholeNumberFromTheTextSpan [49, 50, 48] = some 120 := by decide
  have h5 : readOneTrustedProxyEntry
      [58, 58, 102, 102, 102, 102, 58, 50, 48, 51, 46, 48, 46, 49, 49, 51, 46, 48, 47, 49, 50, 48] = none := by
    obtain ⟨km, hParsed, hKmKind, _⟩ := hMap
    simp only [readOneTrustedProxyEntry, hSlash, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      hNum]
    have hParsed' : parseTheAddress [58, 58, 102, 102, 102, 102, 58, 50, 48, 51, 46, 48, 46, 49, 49, 51, 46, 48] =
        some km := by simpa using hParsed
    simp [hParsed', hKmKind, AddressKind.bitCount, AddressKind.byteCount]
  have h6 : ∃ e, readOneTrustedProxyEntry [49, 48, 46, 48, 46, 48, 46, 48, 47, 43, 50, 52] = some e ∧
      e.kind = .ipv4 ∧ e.prefixBitCount = 24 := by
    have hV4_10 : parseTheIpv4TextIntoTheKey [49, 48, 46, 48, 46, 48, 46, 48] =
        some { bytes := [10, 0, 0, 0] ++ List.replicate 12 0, kind := .ipv4 } := by
      rw [parseTheIpv4TextIntoTheKey_eq_spec]; decide
    have hAddr10 : parseTheAddress [49, 48, 46, 48, 46, 48, 46, 48] =
        some { bytes := [10, 0, 0, 0] ++ List.replicate 12 0, kind := .ipv4 } := by
      simp [parseTheAddress, trimLeftBytes, isAsciiBlank, hV4_10]
    have hSl10 : firstByteIndex [49, 48, 46, 48, 46, 48, 46, 48, 47, 43, 50, 52] 47 = some 8 := by decide
    have hN24 : readTheWholeNumberFromTheTextSpan [43, 50, 52] = some 24 := by decide
    refine ⟨{ bytes := [10, 0, 0, 0] ++ List.replicate 12 0, kind := .ipv4, prefixBitCount := 24 }, ?_, rfl, rfl⟩
    simp [readOneTrustedProxyEntry, hSl10, hN24, hAddr10, AddressKind.bitCount, AddressKind.byteCount]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

def bytesBEVal : Nat → List UInt8 → Nat
  | 0, _ => 0
  | _, [] => 0
  | n + 1, b :: rest => b.toNat * 256 ^ n + bytesBEVal n rest

theorem bytesBEVal_4_eq {bs : List UInt8} (hLen : bs.length ≥ 4) :
    bytesBEVal 4 bs = bytes4ToNat32 bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp at hLen
  · simp [bytesBEVal, bytes4ToNat32, List.getD]; omega

theorem bytesBEVal_16_eq (bs : List UInt8) :
    bytesBEVal 16 bs = bytes16ToNat128 bs := by
  have go : ∀ n xs, bytesBEVal n xs = bytes16ToNat128Go xs n := by
    intro n
    induction n with
    | zero => intro xs; cases xs <;> simp [bytesBEVal, bytes16ToNat128Go]
    | succ m ih =>
        intro xs
        cases xs with
        | nil => simp [bytesBEVal, bytes16ToNat128Go]
        | cons x xs => simp [bytesBEVal, bytes16ToNat128Go, ih xs]
  exact go 16 bs

theorem bytesBEVal_lt : ∀ (n : Nat) (bs : List UInt8), bytesBEVal n bs < 256 ^ n
  | 0, xs => by cases xs <;> simp [bytesBEVal]
  | n + 1, [] => by simp [bytesBEVal]; exact Nat.pow_pos (by omega)
  | n + 1, b :: bs => by
      simp only [bytesBEVal]
      have hb : b.toNat < 256 := b.toBitVec.isLt
      have hRest := bytesBEVal_lt n bs
      have hMul : b.toNat * 256 ^ n + bytesBEVal n bs < (b.toNat + 1) * 256 ^ n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hStep : (b.toNat + 1) * 256 ^ n ≤ 256 * 256 ^ n := Nat.mul_le_mul_right _ hb
      have hPow : 256 * 256 ^ n = 256 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

theorem bytesBEVal_split : ∀ (w k : Nat) (bs : List UInt8),
    w ≤ k → w ≤ bs.length →
    bytesBEVal k bs = bytesBEVal w (bs.take w) * 256 ^ (k - w) + bytesBEVal (k - w) (bs.drop w)
  | 0, k, bs, _, _ => by simp [bytesBEVal]
  | w + 1, 0, _, hwk, _ => by omega
  | w + 1, k + 1, [], _, hwb => by simp at hwb
  | w + 1, k + 1, b :: bs, hwk, hwb => by
      have ih := bytesBEVal_split w k bs (by omega) (by simp at hwb; omega)
      simp only [bytesBEVal, List.take_succ_cons, List.drop_succ_cons, Nat.succ_sub_succ_eq_sub]
      rw [ih, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add]
      have hExp : w + (k - w) = k := by omega
      rw [hExp, Nat.add_assoc]

theorem bytesBEVal_take_inj : ∀ (w : Nat) (xs ys : List UInt8),
    w ≤ xs.length → w ≤ ys.length →
    (bytesBEVal w (xs.take w) = bytesBEVal w (ys.take w) ↔ xs.take w = ys.take w)
  | 0, _, _, _, _ => by simp [bytesBEVal]
  | w + 1, [], _, hx, _ => by simp at hx
  | w + 1, _, [], _, hy => by simp at hy
  | w + 1, x :: xs, y :: ys, hx, hy => by
      simp only [List.take_succ_cons, bytesBEVal, List.cons.injEq]
      have hx' : w ≤ xs.length := by simp at hx; omega
      have hy' : w ≤ ys.length := by simp at hy; omega
      have ih := bytesBEVal_take_inj w xs ys hx' hy'
      have hrx := bytesBEVal_lt w (xs.take w)
      have hry := bytesBEVal_lt w (ys.take w)
      constructor
      · intro hEq
        have hDiv : (x.toNat * 256 ^ w + bytesBEVal w (xs.take w)) / 256 ^ w =
            (y.toNat * 256 ^ w + bytesBEVal w (ys.take w)) / 256 ^ w := congrArg (· / 256 ^ w) hEq
        have hPos : 0 < 256 ^ w := Nat.pow_pos (by omega)
        rw [Nat.mul_comm x.toNat _, Nat.mul_comm y.toNat _, Nat.mul_add_div hPos, Nat.mul_add_div hPos,
          Nat.div_eq_of_lt hrx, Nat.div_eq_of_lt hry, Nat.add_zero, Nat.add_zero] at hDiv
        have hxEq : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hDiv)
        subst hxEq
        have hRem : bytesBEVal w (xs.take w) = bytesBEVal w (ys.take w) := by omega
        exact ⟨rfl, ih.mp hRem⟩
      · intro ⟨hxy, hRest⟩
        subst hxy
        rw [ih.mpr hRest]

theorem cidr_rem_mask_eq (r : Nat) (hr1 : 1 ≤ r) (hr7 : r ≤ 7) (a b : UInt8) :
    ((a &&& ((0xff <<< (8 - r)) &&& 0xff).toUInt8) == (b &&& ((0xff <<< (8 - r)) &&& 0xff).toUInt8)) =
    (a.toNat / 2 ^ (8 - r) == b.toNat / 2 ^ (8 - r)) := by
  have u8_mask_div : ∀ (s : Nat) (hs1 : 1 ≤ s) (hs7 : s ≤ 7) (x : UInt8),
      (x &&& ((0xff <<< s) &&& 0xff).toUInt8).toNat = (x.toNat / 2 ^ s) * 2 ^ s := by
    intro s hs1 hs7 x
    have hCheck : ∀ (k : Nat) (m : Nat),
        checkPow2Go (fun u => ((u &&& m.toUInt8).toNat == (u.toNat / 2 ^ k) * 2 ^ k)) 0 8 = true →
        ∀ u : UInt8, (u &&& m.toUInt8).toNat = (u.toNat / 2 ^ k) * 2 ^ k := by
      intro k m hc u
      exact beq_iff_eq.mp (check256_sound hc u)
    have hCases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hCheck 1 ((0xff <<< 1) &&& 0xff) (by decide) x
    · exact hCheck 2 ((0xff <<< 2) &&& 0xff) (by decide) x
    · exact hCheck 3 ((0xff <<< 3) &&& 0xff) (by decide) x
    · exact hCheck 4 ((0xff <<< 4) &&& 0xff) (by decide) x
    · exact hCheck 5 ((0xff <<< 5) &&& 0xff) (by decide) x
    · exact hCheck 6 ((0xff <<< 6) &&& 0xff) (by decide) x
    · exact hCheck 7 ((0xff <<< 7) &&& 0xff) (by decide) x
  have ha := u8_mask_div (8 - r) (by omega) (by omega) a
  have hb := u8_mask_div (8 - r) (by omega) (by omega) b
  have hBeq : ∀ (x y : UInt8), (x == y) = (x.toNat == y.toNat) := by
    intro x y
    by_cases h : x.toNat = y.toNat
    · have := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); simp [this]
    · have hne : x ≠ y := fun hh => h (congrArg UInt8.toNat hh)
      simp [beq_false_of_ne hne, beq_false_of_ne h]
  rw [hBeq, ha, hb]
  have hPowPos : 0 < 2 ^ (8 - r) := Nat.pow_pos (by omega)
  by_cases hEq : a.toNat / 2 ^ (8 - r) = b.toNat / 2 ^ (8 - r)
  · simp [hEq]
  · simp [beq_false_of_ne hEq, beq_false_of_ne (fun hm => hEq (Nat.mul_right_cancel hPowPos hm))]

theorem bytesBEVal_cons_getD (n : Nat) (bs : List UInt8) (hn : 1 ≤ n) (hb : 1 ≤ bs.length) :
    bytesBEVal n bs = (bs.getD 0 0).toNat * 256 ^ (n - 1) + bytesBEVal (n - 1) (bs.drop 1) := by
  cases bs with
  | nil => simp at hb
  | cons b rest =>
      cases n with
      | zero => omega
      | succ m => simp [bytesBEVal, List.getD]

theorem cidr_be_iff {k : Nat} {xs ys : List UInt8} {p : Nat}
    (hx : k ≤ xs.length) (hy : k ≤ ys.length) (hp : p ≤ 8 * k) :
    ((bytesBEVal k xs / 2 ^ (8 * k - p)) == (bytesBEVal k ys / 2 ^ (8 * k - p))) =
    (if xs.take (p / 8) != ys.take (p / 8) then false
     else if p % 8 == 0 then true
     else ((xs.getD (p / 8) 0 &&& ((0xff <<< (8 - p % 8)) &&& 0xff).toUInt8) ==
           (ys.getD (p / 8) 0 &&& ((0xff <<< (8 - p % 8)) &&& 0xff).toUInt8))) := by
  have hwLeK : p / 8 ≤ k := by omega
  have hwLeX : p / 8 ≤ xs.length := by omega
  have hwLeY : p / 8 ≤ ys.length := by omega
  have hSplitX := bytesBEVal_split (p / 8) k xs hwLeK hwLeX
  have hSplitY := bytesBEVal_split (p / 8) k ys hwLeK hwLeY
  have h256Pow : ∀ m, (2 : Nat) ^ (8 * m) = 256 ^ m := by
    intro m; rw [Nat.pow_mul]
  by_cases hRem0 : p % 8 = 0
  · have hExp : 8 * k - p = 8 * (k - p / 8) := by omega
    rw [hExp, h256Pow, hSplitX, hSplitY]
    have hPos : 0 < 256 ^ (k - p / 8) := Nat.pow_pos (by omega)
    have hrx := bytesBEVal_lt (k - p / 8) (xs.drop (p / 8))
    have hry := bytesBEVal_lt (k - p / 8) (ys.drop (p / 8))
    rw [Nat.mul_comm (bytesBEVal (p / 8) (xs.take (p / 8))) _,
        Nat.mul_comm (bytesBEVal (p / 8) (ys.take (p / 8))) _,
        Nat.mul_add_div hPos, Nat.mul_add_div hPos,
        Nat.div_eq_of_lt hrx, Nat.div_eq_of_lt hry, Nat.add_zero, Nat.add_zero]
    have hInj := bytesBEVal_take_inj (p / 8) xs ys hwLeX hwLeY
    by_cases hTake : xs.take (p / 8) = ys.take (p / 8)
    · have hBeq := hInj.mpr hTake
      simp [hTake, hRem0]
    · have hNe : bytesBEVal (p / 8) (xs.take (p / 8)) ≠ bytesBEVal (p / 8) (ys.take (p / 8)) :=
        fun h => hTake (hInj.mp h)
      have hBne : (xs.take (p / 8) != ys.take (p / 8)) = true := bne_iff_ne.mpr hTake
      simp [beq_false_of_ne hNe, hBne]
  · have hr1 : 1 ≤ p % 8 := by omega
    have hr7 : p % 8 ≤ 7 := by omega
    have hwLtK : p / 8 < k := by omega
    have hkSub1 : 1 ≤ k - p / 8 := by omega
    have hxDropLen : 1 ≤ (xs.drop (p / 8)).length := by simp; omega
    have hyDropLen : 1 ≤ (ys.drop (p / 8)).length := by simp; omega
    have hDropX := bytesBEVal_cons_getD (k - p / 8) (xs.drop (p / 8)) hkSub1 hxDropLen
    have hDropY := bytesBEVal_cons_getD (k - p / 8) (ys.drop (p / 8)) hkSub1 hyDropLen
    have hGetX : (xs.drop (p / 8)).getD 0 0 = xs.getD (p / 8) 0 := by
      simp [List.getD, List.getElem?_drop]
    have hGetY : (ys.drop (p / 8)).getD 0 0 = ys.getD (p / 8) 0 := by
      simp [List.getD, List.getElem?_drop]
    rw [hGetX] at hDropX
    rw [hGetY] at hDropY
    have hPowSplit : 2 ^ (8 * k - p) = 2 ^ (8 - p % 8) * 256 ^ (k - p / 8 - 1) := by
      rw [← h256Pow (k - p / 8 - 1), ← Nat.pow_add]
      congr 1; omega
    have hExp256 : 256 ^ (k - p / 8) = 256 * 256 ^ (k - p / 8 - 1) := by
      have hK : k - p / 8 = (k - p / 8 - 1) + 1 := by omega
      conv => lhs; rw [hK, Nat.pow_succ, Nat.mul_comm]
    have h256Split : 256 = 2 ^ (p % 8) * 2 ^ (8 - p % 8) := by
      rw [← Nat.pow_add, show p % 8 + (8 - p % 8) = 8 from by omega]
    have hSplitFn : ∀ (zs : List UInt8), (zs.length ≥ k) →
        bytesBEVal k zs = bytesBEVal (p / 8) (zs.take (p / 8)) * 256 ^ (k - p / 8) +
          ((zs.getD (p / 8) 0).toNat * 256 ^ (k - p / 8 - 1) +
            bytesBEVal (k - p / 8 - 1) ((zs.drop (p / 8)).drop 1)) := by
      intro zs hzs
      rw [bytesBEVal_split (p / 8) k zs hwLeK (by omega),
          bytesBEVal_cons_getD (k - p / 8) (zs.drop (p / 8)) hkSub1 (by simp; omega)]
      simp [List.getD, List.getElem?_drop]
    have hDivFn : ∀ (zs : List UInt8), (zs.length ≥ k) →
        bytesBEVal k zs / 2 ^ (8 * k - p) =
        bytesBEVal (p / 8) (zs.take (p / 8)) * 2 ^ (p % 8) +
        (zs.getD (p / 8) 0).toNat / 2 ^ (8 - p % 8) := by
      intro zs hzs
      rw [hSplitFn zs hzs, hPowSplit]
      have hTailLt : bytesBEVal (k - p / 8 - 1) ((zs.drop (p / 8)).drop 1) < 256 ^ (k - p / 8 - 1) :=
        bytesBEVal_lt _ _
      have hP1 : 0 < 256 ^ (k - p / 8 - 1) := Nat.pow_pos (by omega)
      have hP2 : 0 < 2 ^ (8 - p % 8) := Nat.pow_pos (by omega)
      rw [Nat.mul_comm (2 ^ (8 - p % 8)) _, ← Nat.div_div_eq_div_mul]
      have hStep : (bytesBEVal (p / 8) (zs.take (p / 8)) * 256 ^ (k - p / 8) +
          ((zs.getD (p / 8) 0).toNat * 256 ^ (k - p / 8 - 1) +
            bytesBEVal (k - p / 8 - 1) ((zs.drop (p / 8)).drop 1))) / 256 ^ (k - p / 8 - 1) =
          bytesBEVal (p / 8) (zs.take (p / 8)) * 256 + (zs.getD (p / 8) 0).toNat := by
        have hFactor : bytesBEVal (p / 8) (zs.take (p / 8)) * 256 ^ (k - p / 8) +
            ((zs.getD (p / 8) 0).toNat * 256 ^ (k - p / 8 - 1) +
              bytesBEVal (k - p / 8 - 1) ((zs.drop (p / 8)).drop 1)) =
            (bytesBEVal (p / 8) (zs.take (p / 8)) * 256 + (zs.getD (p / 8) 0).toNat) * 256 ^ (k - p / 8 - 1) +
            bytesBEVal (k - p / 8 - 1) ((zs.drop (p / 8)).drop 1) := by
          rw [Nat.add_mul, Nat.mul_assoc, ← hExp256]
          omega
        rw [hFactor, Nat.mul_comm _ (256 ^ (k - p / 8 - 1)), Nat.mul_add_div hP1, Nat.div_eq_of_lt hTailLt, Nat.add_zero]
      rw [hStep]
      have hFactor2 : bytesBEVal (p / 8) (zs.take (p / 8)) * 256 + (zs.getD (p / 8) 0).toNat =
          2 ^ (8 - p % 8) * (bytesBEVal (p / 8) (zs.take (p / 8)) * 2 ^ (p % 8)) + (zs.getD (p / 8) 0).toNat := by
        rw [h256Split]
        calc bytesBEVal (p / 8) (zs.take (p / 8)) * (2 ^ (p % 8) * 2 ^ (8 - p % 8)) + (zs.getD (p / 8) 0).toNat
            = (bytesBEVal (p / 8) (zs.take (p / 8)) * 2 ^ (p % 8)) * 2 ^ (8 - p % 8) + (zs.getD (p / 8) 0).toNat := by
              rw [Nat.mul_assoc]
          _ = 2 ^ (8 - p % 8) * (bytesBEVal (p / 8) (zs.take (p / 8)) * 2 ^ (p % 8)) + (zs.getD (p / 8) 0).toNat := by
              rw [Nat.mul_comm (2 ^ (8 - p % 8))]
      rw [hFactor2, Nat.mul_add_div hP2]
    rw [hDivFn xs hx, hDivFn ys hy, cidr_rem_mask_eq (p % 8) hr1 hr7]
    have hDivLtX : (xs.getD (p / 8) 0).toNat / 2 ^ (8 - p % 8) < 2 ^ (p % 8) := by
      have hByte : (xs.getD (p / 8) 0).toNat < 256 := (xs.getD (p / 8) 0).toBitVec.isLt
      have h256E : (xs.getD (p / 8) 0).toNat < 2 ^ (p % 8) * 2 ^ (8 - p % 8) := by rw [← h256Split]; exact hByte
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr h256E
    have hDivLtY : (ys.getD (p / 8) 0).toNat / 2 ^ (8 - p % 8) < 2 ^ (p % 8) := by
      have hByte : (ys.getD (p / 8) 0).toNat < 256 := (ys.getD (p / 8) 0).toBitVec.isLt
      have h256E : (ys.getD (p / 8) 0).toNat < 2 ^ (p % 8) * 2 ^ (8 - p % 8) := by rw [← h256Split]; exact hByte
      exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))).mpr h256E
    have hInj := bytesBEVal_take_inj (p / 8) xs ys hwLeX hwLeY
    have hRemF : (p % 8 == 0) = false := beq_false_of_ne hRem0
    generalize hDx : (xs.getD (p / 8) 0).toNat / 2 ^ (8 - p % 8) = dx at hDivLtX ⊢
    generalize hDy : (ys.getD (p / 8) 0).toNat / 2 ^ (8 - p % 8) = dy at hDivLtY ⊢
    by_cases hTake : xs.take (p / 8) = ys.take (p / 8)
    · simp only [hTake, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hRemF]
      by_cases hDivEq : dx = dy
      · simp [hDivEq]
      · simp [beq_false_of_ne hDivEq, beq_false_of_ne (by omega :
          bytesBEVal (p / 8) (ys.take (p / 8)) * 2 ^ (p % 8) + dx ≠
          bytesBEVal (p / 8) (ys.take (p / 8)) * 2 ^ (p % 8) + dy)]
    · have hPrefNe : bytesBEVal (p / 8) (xs.take (p / 8)) ≠ bytesBEVal (p / 8) (ys.take (p / 8)) :=
        fun h => hTake (hInj.mp h)
      have hSumNe : bytesBEVal (p / 8) (xs.take (p / 8)) * 2 ^ (p % 8) + dx ≠
          bytesBEVal (p / 8) (ys.take (p / 8)) * 2 ^ (p % 8) + dy := by
        intro hEq
        have hP : 0 < 2 ^ (p % 8) := Nat.pow_pos (by omega)
        have hD := congrArg (· / 2 ^ (p % 8)) hEq
        rw [Nat.mul_comm (bytesBEVal (p / 8) (xs.take (p / 8))) _, Nat.mul_comm (bytesBEVal (p / 8) (ys.take (p / 8))) _,
            Nat.mul_add_div hP, Nat.mul_add_div hP, Nat.div_eq_of_lt hDivLtX, Nat.div_eq_of_lt hDivLtY,
            Nat.add_zero, Nat.add_zero] at hD
        exact hPrefNe hD
      simp [beq_false_of_ne hSumNe, bne_iff_ne.mpr hTake]

theorem checkIfTheAddressIsUnderTheProxyEntry_eq_spec
    {addr : AddressKey} {entry : TrustedProxyEntry}
    (hxLen : addr.bytes.length = 16) (hyLen : entry.bytes.length = 16)
    (hNonEmpty : entry.kind ≠ .empty) (hBits : entry.prefixBitCount ≤ entry.kind.bitCount) :
    checkIfTheAddressIsUnderTheProxyEntry addr entry = cidrMatchSpec addr entry := by
  simp only [checkIfTheAddressIsUnderTheProxyEntry, cidrMatchSpec]
  by_cases hKind : addr.kind = entry.kind
  · have hNe : (addr.kind != entry.kind) = false := by simp [hKind]
    simp only [hKind]
    cases hEK : entry.kind with
    | empty => contradiction
    | ipv4 =>
        simp only [inCidrV4, ← bytesBEVal_4_eq (by omega : addr.bytes.length ≥ 4),
          ← bytesBEVal_4_eq (by omega : entry.bytes.length ≥ 4)]
        simp only [hEK, AddressKind.bitCount] at hBits
        exact (cidr_be_iff (k := 4) (by omega) (by omega) hBits).symm
    | ipv6 =>
        simp only [inCidrV6, ← bytesBEVal_16_eq]
        simp only [hEK, AddressKind.bitCount] at hBits
        exact (cidr_be_iff (k := 16) (by omega) (by omega) hBits).symm
  · have hBne : (addr.kind != entry.kind) = true := bne_iff_ne.mpr hKind
    simp [hBne]

theorem checkIfTheAddressIsUnderTheProxyEntry_refl (k : AddressKey) (p : Nat) :
    checkIfTheAddressIsUnderTheProxyEntry k { bytes := k.bytes, kind := k.kind, prefixBitCount := p } = true := by
  simp [checkIfTheAddressIsUnderTheProxyEntry]

theorem checkIfTheAddressIsUnderTheProxyEntry_kind_isolation
    (addr : AddressKey) (entry : TrustedProxyEntry) (h : addr.kind ≠ entry.kind) :
    checkIfTheAddressIsUnderTheProxyEntry addr entry = false := by
  simp [checkIfTheAddressIsUnderTheProxyEntry, bne_iff_ne.mpr h]

theorem checkIfTheAddressIsUnderTheProxyEntry_mono
    {addr : AddressKey} {entry : TrustedProxyEntry} {p1 p2 : Nat}
    (hxLen : addr.bytes.length = 16) (hyLen : entry.bytes.length = 16)
    (hNonEmpty : entry.kind ≠ .empty) (hp12 : p1 ≤ p2) (hp2 : p2 ≤ entry.kind.bitCount)
    (hMatch : checkIfTheAddressIsUnderTheProxyEntry addr { entry with prefixBitCount := p2 } = true) :
    checkIfTheAddressIsUnderTheProxyEntry addr { entry with prefixBitCount := p1 } = true := by
  rw [checkIfTheAddressIsUnderTheProxyEntry_eq_spec (entry := { entry with prefixBitCount := p1 })
    hxLen hyLen hNonEmpty (by omega : p1 ≤ entry.kind.bitCount)]
  rw [checkIfTheAddressIsUnderTheProxyEntry_eq_spec (entry := { entry with prefixBitCount := p2 })
    hxLen hyLen hNonEmpty hp2] at hMatch
  simp only [cidrMatchSpec] at hMatch ⊢
  by_cases hK : addr.kind = entry.kind
  · simp only [hK, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hMatch ⊢
    cases hEK : entry.kind with
    | empty => contradiction
    | ipv4 =>
        simp only [hEK, AddressKind.bitCount, AddressKind.byteCount] at hp2
        simp only [hEK, inCidrV4, beq_iff_eq] at hMatch ⊢
        rw [show 32 - p1 = (32 - p2) + (p2 - p1) from by omega, Nat.pow_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hMatch]
    | ipv6 =>
        simp only [hEK, AddressKind.bitCount, AddressKind.byteCount] at hp2
        simp only [hEK, inCidrV6, beq_iff_eq] at hMatch ⊢
        rw [show 128 - p1 = (128 - p2) + (p2 - p1) from by omega, Nat.pow_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hMatch]
  · simp [bne_iff_ne.mpr hK] at hMatch

-- 3G. Bucket Key (/64 for IPv6) Theorems

theorem buildTheBucketKey_props {k : AddressKey} (hLen : k.bytes.length = 16) :
    let b := buildTheBucketKey k
    b.kind = k.kind ∧ b.bytes.length = 16 ∧
    (k.kind = .ipv6 → b.bytes.take 8 = k.bytes.take 8 ∧ b.bytes.drop 8 = List.replicate 8 0) ∧
    (k.kind ≠ .ipv6 → b = k) := by
  cases hk : k.kind with
  | ipv6 =>
      simp only [buildTheBucketKey, hk, beq_self_eq_true]
      have hTakeLen : (k.bytes.take 8).length = 8 := by simp [hLen]
      refine ⟨rfl, by simp [hTakeLen], fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
      · simp [List.take_append_of_le_length (by omega : 8 ≤ (k.bytes.take 8).length), List.take_take]
      · simp [List.drop_append_of_le_length (by omega : 8 ≤ (k.bytes.take 8).length)]
  | ipv4 => simp [buildTheBucketKey, hk, hLen]
  | empty => simp [buildTheBucketKey, hk, hLen]

theorem buildTheBucketKey_idempotent {k : AddressKey} (hLen : k.bytes.length = 16) :
    buildTheBucketKey (buildTheBucketKey k) = buildTheBucketKey k := by
  cases hk : k.kind with
  | ipv6 =>
      have hTakeLen : (k.bytes.take 8).length = 8 := by simp [hLen]
      simp [buildTheBucketKey, hk, List.take_append_of_le_length (by omega : 8 ≤ (k.bytes.take 8).length),
        List.take_take]
  | ipv4 => simp [buildTheBucketKey, hk]
  | empty => simp [buildTheBucketKey, hk]

theorem buildTheBucketKey_ipv6_slash64_equiv {k1 k2 : AddressKey}
    (hk1 : k1.kind = .ipv6) (hk2 : k2.kind = .ipv6)
    (hl1 : k1.bytes.length = 16) (hl2 : k2.bytes.length = 16) :
    addressKeyEq (buildTheBucketKey k1) (buildTheBucketKey k2) = true ↔
    k1.bytes.take 8 = k2.bytes.take 8 := by
  have h1 := (buildTheBucketKey_props hl1).2.2.1 hk1
  have h2 := (buildTheBucketKey_props hl2).2.2.1 hk2
  have hlB1 := (buildTheBucketKey_props hl1).2.1
  have hlB2 := (buildTheBucketKey_props hl2).2.1
  have hkB1 : (buildTheBucketKey k1).kind = .ipv6 := (buildTheBucketKey_props hl1).1.trans hk1
  have hkB2 : (buildTheBucketKey k2).kind = .ipv6 := (buildTheBucketKey_props hl2).1.trans hk2
  have hFull1 : (buildTheBucketKey k1).bytes = k1.bytes.take 8 ++ List.replicate 8 0 := by
    rw [← List.take_append_drop 8 (buildTheBucketKey k1).bytes, h1.1, h1.2]
  have hFull2 : (buildTheBucketKey k2).bytes = k2.bytes.take 8 ++ List.replicate 8 0 := by
    rw [← List.take_append_drop 8 (buildTheBucketKey k2).bytes, h2.1, h2.2]
  simp only [addressKeyEq, hkB1, hkB2, AddressKind.byteCount,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, beq_iff_eq,
    List.take_of_length_le (by omega : (buildTheBucketKey k1).bytes.length ≤ 16),
    List.take_of_length_le (by omega : (buildTheBucketKey k2).bytes.length ≤ 16)]
  rw [hFull1, hFull2]
  constructor
  · intro hEq
    have := congrArg (List.take 8) hEq
    simpa [List.take_take, List.take_append_of_le_length (by simp [hl1] : 8 ≤ (k1.bytes.take 8).length),
      List.take_append_of_le_length (by simp [hl2] : 8 ≤ (k2.bytes.take 8).length)] using this
  · intro hEq
    rw [hEq]

theorem buildTheBucketKey_ipv4_injective {k1 k2 : AddressKey}
    (hk1 : k1.kind = .ipv4) (hk2 : k2.kind = .ipv4)
    (h : buildTheBucketKey k1 = buildTheBucketKey k2) : k1 = k2 := by
  simpa [buildTheBucketKey, hk1, hk2] using h

-- 3H. Rightmost Public XFF Selection Theorems

theorem findRightmostPublic_eq_spec : ∀ (entries : List (List UInt8)),
    match findRightmostPublic entries.reverse with
    | none => ∀ i (hi : i < entries.length), xffEntryPublic (entries[i]'hi) = none
    | some k =>
        ∃ (i : Nat) (hi : i < entries.length),
          xffEntryPublic (entries[i]'hi) = some k ∧
          ∀ (j : Nat) (hj : j < entries.length), i < j → xffEntryPublic (entries[j]'hj) = none := by
  have hRev : ∀ (rev : List (List UInt8)),
      match findRightmostPublic rev with
      | none => ∀ x ∈ rev, xffEntryPublic x = none
      | some k =>
          ∃ (p : Nat) (hp : p < rev.length),
            xffEntryPublic (rev[p]'hp) = some k ∧
            ∀ (q : Nat) (hq : q < rev.length), q < p → xffEntryPublic (rev[q]'hq) = none := by
    intro rev
    induction rev with
    | nil => simp [findRightmostPublic]
    | cons hd tl ih =>
        have hStep : findRightmostPublic (hd :: tl) =
            match xffEntryPublic hd with
            | some k => some k
            | none => findRightmostPublic tl := by
          simp only [findRightmostPublic, xffEntryPublic]
          split
          · simp [*]
          · cases hA : parseTheAddress (trimBytes hd isTrimWhitespace) with
            | none => simp
            | some cand =>
                by_cases hPub : checkIfTheAddressIsPublicUnicast cand = true <;>
                simp [hPub]
        rw [hStep]
        cases hHd : xffEntryPublic hd with
        | some k =>
            exact ⟨0, by simp, by simpa using hHd, fun q _ hq => by omega⟩
        | none =>
            rcases hTl : findRightmostPublic tl with _ | k <;> rw [hTl] at ih
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hMem
              · exact hHd
              · exact ih x hMem
            · obtain ⟨p, hp, hkP, hEarlier⟩ := ih
              refine ⟨p + 1, by simp; omega, by simpa using hkP, ?_⟩
              intro q hq hqp
              cases q with
              | zero => simpa using hHd
              | succ q' => exact hEarlier q' (by simp at hq; omega) (by omega)
  intro entries
  have hR := hRev entries.reverse
  cases hF : findRightmostPublic entries.reverse with
  | none =>
      rw [hF] at hR
      simp only at hR ⊢
      intro i hi
      apply hR (entries[i]'hi)
      rw [List.mem_reverse]
      exact List.getElem_mem hi
  | some k =>
      rw [hF] at hR
      simp only at hR ⊢
      obtain ⟨p, hp, hkP, hEarlier⟩ := hR
      have hpLen : p < entries.length := by simpa using hp
      let idx := entries.length - 1 - p
      have hIdx : idx < entries.length := by omega
      have hGet : entries.reverse[p]'hp = entries[idx]'hIdx := by
        rw [List.getElem_reverse]
      refine ⟨idx, hIdx, by simpa [hGet] using hkP, ?_⟩
      intro j hj hij
      let q := entries.length - 1 - j
      have hq : q < entries.reverse.length := by simp; omega
      have hGetJ : entries.reverse[q]'hq = entries[j]'hj := by
        rw [List.getElem_reverse]
        congr 1; omega
      rw [← hGetJ]
      exact hEarlier q hq (by omega)

theorem getTheRightmostPublicAddressFromTheForwardeds_eq_spec (forwardeds : List UInt8) :
    RightmostPublicSpec forwardeds (getTheRightmostPublicAddressFromTheForwardeds forwardeds) := by
  exact findRightmostPublic_eq_spec (splitOnByte forwardeds 44)

theorem getTheRightmostPublicAddressFromTheForwardeds_is_public
    {forwardeds : List UInt8} {k : AddressKey}
    (h : getTheRightmostPublicAddressFromTheForwardeds forwardeds = some k) :
    k.kind ≠ .empty ∧ k.bytes.length = 16 ∧ checkIfTheAddressIsPublicUnicast k = true := by
  have hSpec := getTheRightmostPublicAddressFromTheForwardeds_eq_spec forwardeds
  rw [h] at hSpec
  obtain ⟨i, hi, hEntry, _⟩ := hSpec
  simp only [xffEntryPublic] at hEntry
  by_cases hEmpty : (trimBytes ((splitOnByte forwardeds 44)[i]'hi) isTrimWhitespace).isEmpty = true
  · simp [hEmpty] at hEntry
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hEntry
    cases hP : parseTheAddress (trimBytes ((splitOnByte forwardeds 44)[i]'hi) isTrimWhitespace) with
    | none => simp [hP] at hEntry
    | some cand =>
        simp only [hP] at hEntry
        by_cases hPub : checkIfTheAddressIsPublicUnicast cand = true
        · simp only [hPub, ↓reduceIte, Option.some.injEq] at hEntry
          subst hEntry
          have hProps := parseTheAddress_props hP
          exact ⟨hProps.1, hProps.2, hPub⟩
        · simp [hPub] at hEntry

theorem splitOnByteGo_left_prefix : ∀ (xs right cur : List UInt8) (sep : UInt8),
    sep ∉ xs →
    splitOnByteGo (xs ++ [sep] ++ right) sep cur =
      (cur.reverse ++ xs) :: splitOnByteGo right sep []
  | [], right, cur, sep, _ => by simp [splitOnByteGo]
  | x :: xs, right, cur, sep, hNot => by
      have hNe : x ≠ sep := fun h => hNot (by simp [h])
      have hF : (x == sep) = false := beq_false_of_ne hNe
      have ih := splitOnByteGo_left_prefix xs right (x :: cur) sep (fun h => hNot (by simp [h]))
      simpa [splitOnByteGo, hF, List.append_assoc] using ih

theorem findRightmostPublic_append_ignored (xs extra : List (List UInt8)) {k : AddressKey}
    (h : findRightmostPublic xs = some k) :
    findRightmostPublic (xs ++ extra) = some k := by
  induction xs with
  | nil => simp [findRightmostPublic] at h
  | cons hd tl ih =>
      simp only [List.cons_append, findRightmostPublic] at h ⊢
      by_cases hEmpty : (trimBytes hd isTrimWhitespace).isEmpty = true
      · simp only [hEmpty, ↓reduceIte] at h ⊢
        exact ih h
      · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hP : parseTheAddress (trimBytes hd isTrimWhitespace) with
        | none => simp [hP] at h; exact ih h
        | some cand =>
            simp only [hP] at h ⊢
            by_cases hPub : checkIfTheAddressIsPublicUnicast cand = true
            · simp only [hPub, ↓reduceIte] at h ⊢; exact h
            · simp only [hPub, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact ih h

theorem getTheRightmostPublicAddressFromTheForwardeds_left_spoof_invariant
    (left right : List UInt8) {k : AddressKey}
    (hNoComma : (44 : UInt8) ∉ left)
    (hRight : getTheRightmostPublicAddressFromTheForwardeds right = some k) :
    getTheRightmostPublicAddressFromTheForwardeds (left ++ [44] ++ right) = some k := by
  simp only [getTheRightmostPublicAddressFromTheForwardeds, splitOnByte] at hRight ⊢
  rw [splitOnByteGo_left_prefix left right [] 44 hNoComma]
  simp only [List.reverse_cons]
  exact findRightmostPublic_append_ignored (splitOnByteGo right 44 []).reverse [left] hRight

theorem splitOnByteGo_append_suffix : ∀ (xs suffix cur : List UInt8) (sep : UInt8),
    sep ∉ suffix →
    splitOnByteGo (xs ++ [sep] ++ suffix) sep cur =
      splitOnByteGo xs sep cur ++ [suffix]
  | [], suffix, cur, sep, hNot => by
      have goEmpty : ∀ (suf c : List UInt8), sep ∉ suf →
          splitOnByteGo suf sep c = [c.reverse ++ suf] := by
        intro suf c hS
        induction suf generalizing c with
        | nil => simp [splitOnByteGo]
        | cons b rest ih =>
            have hNe : b ≠ sep := fun h => hS (by simp [h])
            have hF : (b == sep) = false := beq_false_of_ne hNe
            simpa [splitOnByteGo, hF, List.append_assoc] using ih (b :: c) (fun h => hS (by simp [h]))
      simp only [splitOnByteGo, List.nil_append, List.cons_append, beq_self_eq_true, ↓reduceIte,
        List.cons.injEq, true_and]
      simpa using goEmpty suffix [] hNot
  | x :: xs, suffix, cur, sep, hNot => by
      simp only [List.cons_append, splitOnByteGo]
      by_cases hx : x == sep
      · simp only [hx, ↓reduceIte, List.cons_append, List.cons.injEq, true_and]
        exact splitOnByteGo_append_suffix xs suffix [] sep hNot
      · have hxF : (x == sep) = false := Bool.eq_false_iff.mpr hx
        simp only [hxF, Bool.false_eq_true, ↓reduceIte]
        exact splitOnByteGo_append_suffix xs suffix (x :: cur) sep hNot

theorem getTheRightmostPublicAddressFromTheForwardeds_skips_nonpublic_tail
    (xs priv : List UInt8) (hNoComma : (44 : UInt8) ∉ priv) (hNonPub : xffEntryPublic priv = none) :
    getTheRightmostPublicAddressFromTheForwardeds (xs ++ [44] ++ priv) =
      getTheRightmostPublicAddressFromTheForwardeds xs := by
  simp only [getTheRightmostPublicAddressFromTheForwardeds, splitOnByte]
  rw [splitOnByteGo_append_suffix xs priv [] 44 hNoComma, List.reverse_append, List.reverse_singleton]
  simp only [List.singleton_append, findRightmostPublic]
  simp only [xffEntryPublic] at hNonPub
  by_cases hEmpty : (trimBytes priv isTrimWhitespace).isEmpty = true
  · simp [hEmpty]
  · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte] at hNonPub ⊢
    cases hP : parseTheAddress (trimBytes priv isTrimWhitespace) with
    | none => simp
    | some cand =>
        simp only [hP] at hNonPub ⊢
        by_cases hPub : checkIfTheAddressIsPublicUnicast cand = true
        · simp [hPub] at hNonPub
        · simp [hPub]

-- 3I. Rendering Round-Trip & Caller-Address Resolution Theorems

theorem renderU8Dec_props (b : UInt8) :
    validIpv4Octet (renderU8Dec b) = true ∧
    decFoldNat (renderU8Dec b) 0 = b.toNat ∧
    (46 : UInt8) ∉ renderU8Dec b ∧
    (58 : UInt8) ∉ renderU8Dec b ∧
    renderU8Dec b ≠ [] ∧
    isAsciiBlank ((renderU8Dec b).getD 0 0) = false := by
  have hAll : ∀ x : UInt8,
      (validIpv4Octet (renderU8Dec x) &&
       (decFoldNat (renderU8Dec x) 0 == x.toNat) &&
       !((46 : UInt8) ∈ renderU8Dec x) &&
       !((58 : UInt8) ∈ renderU8Dec x) &&
       !(renderU8Dec x).isEmpty &&
       !isAsciiBlank ((renderU8Dec x).getD 0 0)) = true :=
    check256_sound (by decide)
  have hb := hAll b
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  exact ⟨hb.1.1.1.1.1, hb.1.1.1.1.2,
    decide_eq_false_iff_not.mp hb.1.1.1.2,
    decide_eq_false_iff_not.mp hb.1.1.2,
    List.isEmpty_eq_false_iff.mp hb.1.2,
    hb.2⟩

theorem splitOnByteGo_no_sep : ∀ (xs curRev : List UInt8) (sep : UInt8),
    sep ∉ xs →
    splitOnByteGo xs sep curRev = [curRev.reverse ++ xs]
  | [], _, _, _ => by simp [splitOnByteGo]
  | x :: xs, curRev, sep, hNot => by
      have hNe : x ≠ sep := fun h => hNot (by simp [h])
      have hxF : (x == sep) = false := beq_false_of_ne hNe
      simpa [splitOnByteGo, hxF, List.append_assoc] using
        splitOnByteGo_no_sep xs (x :: curRev) sep (fun h => hNot (by simp [h]))

theorem splitOnByteGo_join4 (a b c d : List UInt8)
    (ha : (46 : UInt8) ∉ a) (hb : (46 : UInt8) ∉ b)
    (hc : (46 : UInt8) ∉ c) (hd : (46 : UInt8) ∉ d) :
    splitOnByte (a ++ [46] ++ b ++ [46] ++ c ++ [46] ++ d) 46 = [a, b, c, d] := by
  have h3 := splitOnByteGo_append_suffix (a ++ [46] ++ b ++ [46] ++ c) d [] 46 hd
  have h2 := splitOnByteGo_append_suffix (a ++ [46] ++ b) c [] 46 hc
  have h1 := splitOnByteGo_append_suffix a b [] 46 hb
  have h0 := splitOnByteGo_no_sep a [] 46 ha
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h0 h1 h2 h3 ⊢
  rw [splitOnByte, h3, h2, h1, h0]
  simp

theorem parseTheIpv4TextIntoTheKey_renderTheAddressKey {k : AddressKey} (hk : k.kind = .ipv4)
    {s : List UInt8} (hr : renderTheAddressKey k = some s) :
    parseTheIpv4TextIntoTheKey s =
      some { bytes := [k.bytes.getD 0 0, k.bytes.getD 1 0, k.bytes.getD 2 0, k.bytes.getD 3 0] ++ List.replicate 12 0, kind := .ipv4 } := by
  simp only [renderTheAddressKey, hk] at hr
  injection hr with hs
  subst hs
  have p0 := renderU8Dec_props (k.bytes.getD 0 0)
  have p1 := renderU8Dec_props (k.bytes.getD 1 0)
  have p2 := renderU8Dec_props (k.bytes.getD 2 0)
  have p3 := renderU8Dec_props (k.bytes.getD 3 0)
  rw [parseTheIpv4TextIntoTheKey_eq_spec]
  simp only [parseIpv4Spec, splitOnByteGo_join4 _ _ _ _ p0.2.2.1 p1.2.2.1 p2.2.2.1 p3.2.2.1,
    p0.1, p1.1, p2.1, p3.1, Bool.and_self, ↓reduceIte, p0.2.1, p1.2.1, p2.2.1, p3.2.1]
  simp only [UInt8.ofNat_toNat]

theorem parseTheAddress_renderTheAddressKey_v4 {k : AddressKey} (hk : k.kind = .ipv4)
    (hLen : 4 ≤ k.bytes.length)
    {s : List UInt8} (hr : renderTheAddressKey k = some s) :
    ∃ k', parseTheAddress s = some k' ∧ k'.kind = .ipv4 ∧ addressKeyEq k' k = true := by
  have hp4 := parseTheIpv4TextIntoTheKey_renderTheAddressKey hk hr
  simp only [renderTheAddressKey, hk] at hr
  injection hr with hs
  subst hs
  have p0 := renderU8Dec_props (k.bytes.getD 0 0)
  have hTrim : trimLeftBytes (renderU8Dec (k.bytes.getD 0 0) ++ [46] ++
      renderU8Dec (k.bytes.getD 1 0) ++ [46] ++ renderU8Dec (k.bytes.getD 2 0) ++ [46] ++
      renderU8Dec (k.bytes.getD 3 0)) isAsciiBlank =
      renderU8Dec (k.bytes.getD 0 0) ++ [46] ++ renderU8Dec (k.bytes.getD 1 0) ++ [46] ++
      renderU8Dec (k.bytes.getD 2 0) ++ [46] ++ renderU8Dec (k.bytes.getD 3 0) := by
    cases h0 : renderU8Dec (k.bytes.getD 0 0) with
    | nil => exact absurd h0 p0.2.2.2.2.1
    | cons x xs =>
        have hB : isAsciiBlank x = false := by
          have hb := p0.2.2.2.2.2
          rw [h0] at hb
          simpa [List.getD] using hb
        simp [List.cons_append, trimLeftBytes, hB]
  have hNe : (renderU8Dec (k.bytes.getD 0 0) ++ [46] ++ renderU8Dec (k.bytes.getD 1 0) ++ [46] ++
      renderU8Dec (k.bytes.getD 2 0) ++ [46] ++ renderU8Dec (k.bytes.getD 3 0)).isEmpty = false := by
    cases h0 : renderU8Dec (k.bytes.getD 0 0) with
    | nil => exact absurd h0 p0.2.2.2.2.1
    | cons _ _ => simp [List.cons_append]
  have hTake4 : k.bytes.take 4 = [k.bytes.getD 0 0, k.bytes.getD 1 0, k.bytes.getD 2 0, k.bytes.getD 3 0] := by
    cases hb : k.bytes with
    | nil => simp [hb] at hLen
    | cons b0 r0 => cases r0 with
      | nil => simp [hb] at hLen
      | cons b1 r1 => cases r1 with
        | nil => simp [hb] at hLen
        | cons b2 r2 => cases r2 with
          | nil => simp [hb] at hLen
          | cons b3 r3 => simp [List.getD]
  have hPA : parseTheAddress (renderU8Dec (k.bytes.getD 0 0) ++ [46] ++ renderU8Dec (k.bytes.getD 1 0) ++ [46] ++
      renderU8Dec (k.bytes.getD 2 0) ++ [46] ++ renderU8Dec (k.bytes.getD 3 0)) =
      some { bytes := [k.bytes.getD 0 0, k.bytes.getD 1 0, k.bytes.getD 2 0, k.bytes.getD 3 0] ++ List.replicate 12 0, kind := .ipv4 } := by
    simp only [parseTheAddress, hTrim, hNe, Bool.false_eq_true, ↓reduceIte, hp4]
  refine ⟨_, hPA, rfl, ?_⟩
  simp only [addressKeyEq, hk, AddressKind.byteCount, hTake4]
  simp

theorem hexLowerChar_props (d : Nat) (hd : d < 16) :
    hexValue (hexLowerChar d) = d ∧
    isAsciiXdigit (hexLowerChar d) = true ∧
    isAsciiBlank (hexLowerChar d) = false ∧
    hexLowerChar d ≠ 46 ∧
    hexLowerChar d ≠ 58 ∧
    hexLowerChar d ≠ 43 ∧
    hexLowerChar d ≠ 45 := by
  have hdCases :
      d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by
    omega
  rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem renderU16Hex_props (v : Nat) (hv : v < 65536) :
    let g := renderU16Hex v
    1 ≤ g.length ∧ g.length ≤ 4 ∧
    (46 : UInt8) ∉ g ∧ (58 : UInt8) ∉ g ∧
    (∀ b ∈ g, isAsciiXdigit b = true ∧ isAsciiBlank b = false ∧ b ≠ 43 ∧ b ≠ 45 ∧ b ≠ 46 ∧ b ≠ 58) ∧
    hexFoldNat g 0 = v ∧
    c3ToUShortHex g = some (UInt16.ofNat v) := by
  have hvMod : v % 65536 = v := Nat.mod_eq_of_lt hv
  let d0 := v / 4096
  let d1 := (v / 256) % 16
  let d2 := (v / 16) % 16
  let d3 := v % 16
  have p0 := hexLowerChar_props d0 (by omega)
  have p1 := hexLowerChar_props d1 (by omega)
  have p2 := hexLowerChar_props d2 (by omega)
  have p3 := hexLowerChar_props d3 (by omega)
  have hCheckDig : ∀ (xs : List UInt8),
      1 ≤ xs.length → xs.length ≤ 4 →
      (∀ b ∈ xs, isAsciiXdigit b = true) →
      hexFoldNat xs 0 = v →
      c3ToUShortHex xs = some (UInt16.ofNat v) := by
    intro xs hL1 hL4 hAll hFold
    have hFirst : isAsciiXdigit (xs.getD 0 0) = true := by
      cases xs with | nil => simp at hL1 | cons x _ => exact hAll x (by simp)
    have hLast : isAsciiXdigit (xs.getD (xs.length - 1) 0) = true := by
      cases xs with
      | nil => simp at hL1
      | cons x xs' =>
          have hm : (x :: xs').getD ((x :: xs').length - 1) 0 ∈ (x :: xs') := by
            have hLt : (x :: xs').length - 1 < (x :: xs').length := by simp
            simp [List.getD, List.getElem_mem]
          exact hAll _ hm
    have hIff := (c3ToUShortHex_eq_strictHex hL1 hL4 hFirst hLast (UInt16.ofNat v)).mpr
    refine hIff ⟨List.all_eq_true.mpr hAll, ?_⟩
    rw [hFold, UInt16.toNat_ofNat', Nat.mod_eq_of_lt hv]
  dsimp only
  rw [renderU16Hex, hvMod]
  by_cases h4096 : v ≥ 4096
  · have hFold4 : hexFoldNat [hexLowerChar d0, hexLowerChar d1, hexLowerChar d2, hexLowerChar d3] 0 = v := by
      simp [hexFoldNat, List.foldl_cons, p0.1, p1.1, p2.1, p3.1]; omega
    simp only [h4096, ↓reduceIte]
    have hAll : ∀ b ∈ [hexLowerChar d0, hexLowerChar d1, hexLowerChar d2, hexLowerChar d3],
        isAsciiXdigit b = true ∧ isAsciiBlank b = false ∧ b ≠ 43 ∧ b ≠ 45 ∧ b ≠ 46 ∧ b ≠ 58 := by
      intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨p0.2.1, p0.2.2.1, p0.2.2.2.2.2.1, p0.2.2.2.2.2.2, p0.2.2.2.1, p0.2.2.2.2.1⟩
      · exact ⟨p1.2.1, p1.2.2.1, p1.2.2.2.2.2.1, p1.2.2.2.2.2.2, p1.2.2.2.1, p1.2.2.2.2.1⟩
      · exact ⟨p2.2.1, p2.2.2.1, p2.2.2.2.2.2.1, p2.2.2.2.2.2.2, p2.2.2.2.1, p2.2.2.2.2.1⟩
      · exact ⟨p3.2.1, p3.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2, p3.2.2.2.1, p3.2.2.2.2.1⟩
    exact ⟨by simp, by simp, fun h => (hAll 46 h).2.2.2.2.1 rfl,
      fun h => (hAll 58 h).2.2.2.2.2 rfl, hAll, hFold4,
      hCheckDig _ (by simp) (by simp) (fun b hb => (hAll b hb).1) hFold4⟩
  · by_cases h256 : v ≥ 256
    · have hFold3 : hexFoldNat [hexLowerChar d1, hexLowerChar d2, hexLowerChar d3] 0 = v := by
        simp [hexFoldNat, List.foldl_cons, p1.1, p2.1, p3.1]; omega
      simp only [h4096, h256, ↓reduceIte]
      have hAll : ∀ b ∈ [hexLowerChar d1, hexLowerChar d2, hexLowerChar d3],
          isAsciiXdigit b = true ∧ isAsciiBlank b = false ∧ b ≠ 43 ∧ b ≠ 45 ∧ b ≠ 46 ∧ b ≠ 58 := by
        intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨p1.2.1, p1.2.2.1, p1.2.2.2.2.2.1, p1.2.2.2.2.2.2, p1.2.2.2.1, p1.2.2.2.2.1⟩
        · exact ⟨p2.2.1, p2.2.2.1, p2.2.2.2.2.2.1, p2.2.2.2.2.2.2, p2.2.2.2.1, p2.2.2.2.2.1⟩
        · exact ⟨p3.2.1, p3.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2, p3.2.2.2.1, p3.2.2.2.2.1⟩
      exact ⟨by simp, by simp, fun h => (hAll 46 h).2.2.2.2.1 rfl,
        fun h => (hAll 58 h).2.2.2.2.2 rfl, hAll, hFold3,
        hCheckDig _ (by simp) (by simp) (fun b hb => (hAll b hb).1) hFold3⟩
    · by_cases h16 : v ≥ 16
      · have hFold2 : hexFoldNat [hexLowerChar d2, hexLowerChar d3] 0 = v := by
          simp [hexFoldNat, List.foldl_cons, p2.1, p3.1]; omega
        simp only [h4096, h256, h16, ↓reduceIte]
        have hAll : ∀ b ∈ [hexLowerChar d2, hexLowerChar d3],
            isAsciiXdigit b = true ∧ isAsciiBlank b = false ∧ b ≠ 43 ∧ b ≠ 45 ∧ b ≠ 46 ∧ b ≠ 58 := by
          intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨p2.2.1, p2.2.2.1, p2.2.2.2.2.2.1, p2.2.2.2.2.2.2, p2.2.2.2.1, p2.2.2.2.2.1⟩
          · exact ⟨p3.2.1, p3.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2, p3.2.2.2.1, p3.2.2.2.2.1⟩
        exact ⟨by simp, by simp, fun h => (hAll 46 h).2.2.2.2.1 rfl,
          fun h => (hAll 58 h).2.2.2.2.2 rfl, hAll, hFold2,
          hCheckDig _ (by simp) (by simp) (fun b hb => (hAll b hb).1) hFold2⟩
      · have hFold1 : hexFoldNat [hexLowerChar d3] 0 = v := by
          simp [hexFoldNat, List.foldl_cons, p3.1]; omega
        simp only [h4096, h256, h16, ↓reduceIte]
        have hAll : ∀ b ∈ [hexLowerChar d3],
            isAsciiXdigit b = true ∧ isAsciiBlank b = false ∧ b ≠ 43 ∧ b ≠ 45 ∧ b ≠ 46 ∧ b ≠ 58 := by
          intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          subst hb
          exact ⟨p3.2.1, p3.2.2.1, p3.2.2.2.2.2.1, p3.2.2.2.2.2.2, p3.2.2.2.1, p3.2.2.2.2.1⟩
        exact ⟨by simp, by simp, fun h => (hAll 46 h).2.2.2.2.1 rfl,
          fun h => (hAll 58 h).2.2.2.2.2 rfl, hAll, hFold1,
          hCheckDig _ (by simp) (by simp) (fun b hb => (hAll b hb).1) hFold1⟩

theorem firstColonOrDotOffset_none_of_not_mem (xs : List UInt8)
    (h46 : (46 : UInt8) ∉ xs) (h58 : (58 : UInt8) ∉ xs) :
    firstColonOrDotOffset xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx46 : (x == 46) = false := beq_false_of_ne fun h => h46 (by simp [h])
      have hx58 : (x == 58) = false := beq_false_of_ne fun h => h58 (by simp [h])
      simp [firstColonOrDotOffset, hx46, hx58,
        ih (fun h => h46 (by simp [h])) (fun h => h58 (by simp [h]))]

theorem firstColonOrDotOffset_colon_after (g rest : List UInt8)
    (h46 : (46 : UInt8) ∉ g) (h58 : (58 : UInt8) ∉ g) :
    firstColonOrDotOffset (g ++ 58 :: rest) = some (g.length, false) := by
  induction g with
  | nil => simp [firstColonOrDotOffset]
  | cons x xs ih =>
      have hx46 : (x == 46) = false := beq_false_of_ne fun h => h46 (by simp [h])
      have hx58 : (x == 58) = false := beq_false_of_ne fun h => h58 (by simp [h])
      have hRec := ih (fun h => h46 (by simp [h])) (fun h => h58 (by simp [h]))
      simp [List.cons_append, firstColonOrDotOffset, hx46, hx58, hRec]

theorem parseIpv6Loop_renderGroups :
    ∀ (gs : List (List UInt8)) (vs headVals : List UInt16) (pre : List UInt8),
      gs.length = vs.length →
      gs ≠ [] →
      headVals.length + gs.length = 8 →
      (∀ i, i < gs.length →
        1 ≤ (gs.getD i []).length ∧ (gs.getD i []).length ≤ 4 ∧
        (46 : UInt8) ∉ gs.getD i [] ∧ (58 : UInt8) ∉ gs.getD i [] ∧
        (∀ b ∈ gs.getD i [], isAsciiXdigit b = true) ∧
        c3ToUShortHex (gs.getD i []) = some (vs.getD i 0)) →
      parseIpv6Loop (pre ++ joinBytesSep 58 gs) pre.length headVals [] (-1) =
        some { bytes := encodeUInt16GroupsBE (headVals ++ vs), kind := .ipv6 }
  | [], _, _, _, _, hNe, _, _ => absurd rfl hNe
  | [g], [v], headVals, pre, _, _, hSum, hAll => by
      have hgProp := hAll 0 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at hgProp
      rcases hgProp with ⟨hgLen1, hgLen4, hg46, hg58, hgXd, hgHex⟩
      have hgNe : g ≠ [] := fun h => by subst h; simp at hgLen1
      cases g with
      | nil => contradiction
      | cons g0 gs' =>
          have hg0Ne58 : (g0 == 58) = false := beq_false_of_ne fun h => hg58 (by simp [h])
          have hDrop : (pre ++ joinBytesSep 58 [g0 :: gs']).drop pre.length = g0 :: gs' := by
            simp [joinBytesSep]
          have hLt : pre.length < (pre ++ joinBytesSep 58 [g0 :: gs']).length := by
            simp [joinBytesSep]
          have hCur : ((pre ++ joinBytesSep 58 [g0 :: gs'])[pre.length]'hLt == 58) = false := by
            simp only [joinBytesSep, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
            exact hg0Ne58
          have hFcd : firstColonOrDotOffset (g0 :: gs') = none :=
            firstColonOrDotOffset_none_of_not_mem _ hg46 hg58
          have hFirstXd : isAsciiXdigit ((g0 :: gs').getD 0 0) = true := hgXd g0 (by simp)
          have hLastXd : isAsciiXdigit ((g0 :: gs').getD ((g0 :: gs').length - 1) 0) = true := by
            have hm : (g0 :: gs').getD ((g0 :: gs').length - 1) 0 ∈ (g0 :: gs') := by
              simp [List.getD, List.getElem_mem]
            exact hgXd _ hm
          have hHvLt : ¬ headVals.length ≥ 8 := by simp at hSum; omega
          rw [parseIpv6Loop]
          have hOut1 : ¬ pre.length ≥ (pre ++ joinBytesSep 58 [g0 :: gs']).length := by
            simp [joinBytesSep]
          simp only [hOut1, ↓reduceDIte, hCur, Bool.false_eq_true, hDrop, hFcd, hgHex]
          have hLenZero : ¬ ((g0 :: gs').length == 0 || (g0 :: gs').length > 4) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
            omega
          have hNotXdF : ¬ (!(isAsciiXdigit ((g0 :: gs').getD 0 0) &&
              isAsciiXdigit ((g0 :: gs').getD ((g0 :: gs').length - 1) 0))) = true := by
            intro hFalse
            have hG0 : isAsciiXdigit g0 = true := by simpa [List.getD] using hFirstXd
            have hLenLt : (g0 :: gs').length - 1 < (g0 :: gs').length := by simp
            have hGN : isAsciiXdigit ((g0 :: gs')[(g0 :: gs').length - 1]) = true := by
              simpa [List.getD, List.getElem?_eq_getElem hLenLt] using hLastXd
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_eq_getElem hLenLt, hG0, hGN] at hFalse
            cases hFalse
          simp only [hLenZero, Bool.false_eq_true, hNotXdF, ↓reduceIte, show ((-1 : Int) ≥ 0) = false from by decide,
            hHvLt]
          rw [parseIpv6Loop]
          have hOut2 : (pre ++ joinBytesSep 58 [g0 :: gs']).length ≥ (pre ++ joinBytesSep 58 [g0 :: gs']).length :=
            Nat.le_refl _
          simp only [hOut2, ↓reduceDIte, finishIpv6Key, show ((-1 : Int) ≥ 0) = false from by decide,
            List.length_nil, Nat.add_zero]
          have hEq8 : (headVals ++ [v]).length = 8 := by simp at hSum ⊢; omega
          simp [hEq8]
  | [g], [], _, _, hLen, _, _, _ => by simp at hLen
  | [g], _ :: _ :: _, _, _, hLen, _, _, _ => by simp at hLen
  | g :: g' :: gs', v :: v' :: vs', headVals, pre, hLen, _, hSum, hAll => by
      have hgProp := hAll 0 (by simp)
      have hg'Prop := hAll 1 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hgProp hg'Prop
      rcases hgProp with ⟨hgLen1, hgLen4, hg46, hg58, hgXd, hgHex⟩
      rcases hg'Prop with ⟨hg'Len1, _, _, _, _, _⟩
      cases g with
      | nil => simp at hgLen1
      | cons g0 gs0 =>
          have hg0Ne58 : (g0 == 58) = false := beq_false_of_ne fun h => hg58 (by simp [h])
          have hDrop : (pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs')).drop pre.length =
              (g0 :: gs0) ++ 58 :: joinBytesSep 58 (g' :: gs') := by
            simp [joinBytesSep]
          have hFcd : firstColonOrDotOffset ((g0 :: gs0) ++ 58 :: joinBytesSep 58 (g' :: gs')) =
              some ((g0 :: gs0).length, false) :=
            firstColonOrDotOffset_colon_after _ _ hg46 hg58
          have hTake : ((g0 :: gs0) ++ 58 :: joinBytesSep 58 (g' :: gs')).take (g0 :: gs0).length = g0 :: gs0 :=
            List.take_left' rfl
          have hFirstXd : isAsciiXdigit ((g0 :: gs0).getD 0 0) = true := hgXd g0 (by simp)
          have hLastXd : isAsciiXdigit ((g0 :: gs0).getD ((g0 :: gs0).length - 1) 0) = true := by
            have hm : (g0 :: gs0).getD ((g0 :: gs0).length - 1) 0 ∈ (g0 :: gs0) := by
              simp [List.getD, List.getElem_mem]
            exact hgXd _ hm
          have hJLen : (joinBytesSep 58 (g' :: gs')).length ≥ 1 := by
            cases gs' with
            | nil => simp [joinBytesSep]; omega
            | cons _ _ => simp [joinBytesSep]; omega
          have hNextLt : pre.length + (g0 :: gs0).length + 1 <
              (pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs')).length := by
            simp only [List.length_append, List.length_cons, joinBytesSep]; omega
          have hHvLt : ¬ headVals.length ≥ 8 := by simp at hSum; omega
          have hOut1 : ¬ pre.length ≥ (pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs')).length := by
            simp only [List.length_append, List.length_cons, joinBytesSep]; omega
          have hCur : ((pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs'))[pre.length]'
              (by simp only [List.length_append, List.length_cons, joinBytesSep]; omega) == 58) = false := by
            simp only [joinBytesSep, List.getElem_append_right (Nat.le_refl _), Nat.sub_self]
            exact hg0Ne58
          rw [parseIpv6Loop]
          simp only [hOut1, ↓reduceDIte, hCur, Bool.false_eq_true, hDrop, hFcd, hTake, hgHex]
          have hLenZero : ¬ ((g0 :: gs0).length == 0 || (g0 :: gs0).length > 4) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
            omega
          have hNotXdF : ¬ (!(isAsciiXdigit ((g0 :: gs0).getD 0 0) &&
              isAsciiXdigit ((g0 :: gs0).getD ((g0 :: gs0).length - 1) 0))) = true := by
            intro hFalse
            have hG0 : isAsciiXdigit g0 = true := by simpa [List.getD] using hFirstXd
            have hLenLt : (g0 :: gs0).length - 1 < (g0 :: gs0).length := by simp
            have hGN : isAsciiXdigit ((g0 :: gs0)[(g0 :: gs0).length - 1]) = true := by
              simpa [List.getD, List.getElem?_eq_getElem hLenLt] using hLastXd
            simp only [List.getD, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_eq_getElem hLenLt, hG0, hGN] at hFalse
            cases hFalse
          have hNotOutNext : ¬ pre.length + (g0 :: gs0).length + 1 ≥
              (pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs')).length := by omega
          simp only [hLenZero, Bool.false_eq_true, hNotXdF, hNotOutNext, ↓reduceIte,
            show ((-1 : Int) ≥ 0) = false from by decide, hHvLt]
          have hAppBs : pre ++ joinBytesSep 58 ((g0 :: gs0) :: g' :: gs') =
              (pre ++ (g0 :: gs0) ++ [58]) ++ joinBytesSep 58 (g' :: gs') := by
            simp [joinBytesSep, List.append_assoc]
          have hNextLen : (pre ++ (g0 :: gs0) ++ [58]).length = pre.length + (g0 :: gs0).length + 1 := by
            simp; omega
          rw [hAppBs, ← hNextLen]
          have ih := parseIpv6Loop_renderGroups (g' :: gs') (v' :: vs') (headVals ++ [v])
            (pre ++ (g0 :: gs0) ++ [58]) (by simp at hLen ⊢; exact hLen) (by simp)
            (by simp at hSum ⊢; omega)
            (fun i hi => by
              have hShifted := hAll (i + 1) (by simp at hi ⊢; omega)
              simpa [List.getD] using hShifted)
          simpa [List.append_assoc] using ih
  | _ :: _ :: _, [], _, _, hLen, _, _, _ => by simp at hLen
  | _ :: _ :: _, [_], _, _, hLen, _, _, _ => by simp at hLen

theorem parseTheIpv6TextIntoTheKey_renderTheAddressKey {k : AddressKey}
    (hk : k.kind = .ipv6) (hLen : k.bytes.length = 16)
    {s : List UInt8} (hr : renderTheAddressKey k = some s) :
    parseTheIpv6TextIntoTheKey s = some k := by
  simp only [renderTheAddressKey, hk] at hr
  injection hr with hs
  subst hs
  let gs := (List.range 8).map fun i => renderU16Hex (readSegment16BE k.bytes i)
  let vs := (List.range 8).map fun i => UInt16.ofNat (readSegment16BE k.bytes i)
  have hSegLt : ∀ i, readSegment16BE k.bytes i < 65536 := by
    intro i
    simp only [readSegment16BE]
    have h0 : (k.bytes.getD (i * 2) 0).toNat < 256 := (k.bytes.getD (i * 2) 0).toBitVec.isLt
    have h1 : (k.bytes.getD (i * 2 + 1) 0).toNat < 256 := (k.bytes.getD (i * 2 + 1) 0).toBitVec.isLt
    omega
  have hProp : ∀ i, i < gs.length →
      1 ≤ (gs.getD i []).length ∧ (gs.getD i []).length ≤ 4 ∧
      (46 : UInt8) ∉ gs.getD i [] ∧ (58 : UInt8) ∉ gs.getD i [] ∧
      (∀ b ∈ gs.getD i [], isAsciiXdigit b = true) ∧
      c3ToUShortHex (gs.getD i []) = some (vs.getD i 0) := by
    intro i hi
    have hi8 : i < 8 := by simp [gs] at hi; exact hi
    have hGetG : gs.getD i [] = renderU16Hex (readSegment16BE k.bytes i) := by
      simp [gs, List.getD, hi8]
    have hGetV : vs.getD i 0 = UInt16.ofNat (readSegment16BE k.bytes i) := by
      simp [vs, List.getD, hi8]
    have hPr := renderU16Hex_props (readSegment16BE k.bytes i) (hSegLt i)
    rw [hGetG, hGetV]
    exact ⟨hPr.1, hPr.2.1, hPr.2.2.1, hPr.2.2.2.1, fun b hb => (hPr.2.2.2.2.1 b hb).1, hPr.2.2.2.2.2.2⟩
  have hLoop := parseIpv6Loop_renderGroups gs vs [] [] (by simp [gs, vs]) (by simp [gs]) (by simp [gs]) hProp
  simp only [List.nil_append] at hLoop
  have hHeadNe58 : (joinBytesSep 58 gs).head? ≠ some 58 := by
    have p0 := renderU16Hex_props (readSegment16BE k.bytes 0) (hSegLt 0)
    have h0Len := p0.1
    cases h0 : renderU16Hex (readSegment16BE k.bytes 0) with
    | nil => rw [h0] at h0Len; simp at h0Len
    | cons b0 bs0 =>
        have hb0Ne58 : b0 ≠ 58 := by
          have := p0.2.2.2.1; rw [h0] at this; exact fun h => this (by simp [h])
        simp [gs, List.range, List.range.loop, joinBytesSep, h0, hb0Ne58]
  have hParse : parseTheIpv6TextIntoTheKey (joinBytesSep 58 gs) =
      some { bytes := encodeUInt16GroupsBE vs, kind := .ipv6 } := by
    cases hJ : joinBytesSep 58 gs with
    | nil =>
        have : (joinBytesSep 58 gs).length ≥ 1 := by
          simp [gs, List.range, List.range.loop, joinBytesSep]
          have := (renderU16Hex_props (readSegment16BE k.bytes 0) (hSegLt 0)).1
          omega
        rw [hJ] at this; simp at this
    | cons x xs =>
        have hxNe58 : (x == 58) = false := beq_false_of_ne fun h => hHeadNe58 (by simp [hJ, h])
        simp only [parseTheIpv6TextIntoTheKey, hxNe58, Bool.false_eq_true, ↓reduceIte]
        simpa [hJ] using hLoop
  have hBytesEq : encodeUInt16GroupsBE vs = k.bytes := by
    have hPairBE : ∀ (x y : UInt8),
        ((UInt16.ofNat (x.toNat * 256 + y.toNat)).toNat / 256).toUInt8 = x ∧
        ((UInt16.ofNat (x.toNat * 256 + y.toNat)).toNat % 256).toUInt8 = y := by
      intro x y
      have hx : x.toNat < 256 := x.toBitVec.isLt
      have hy : y.toNat < 256 := y.toBitVec.isLt
      have hMod : (UInt16.ofNat (x.toNat * 256 + y.toNat)).toNat = x.toNat * 256 + y.toNat := by
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [hMod, show (x.toNat * 256 + y.toNat) / 256 = x.toNat from by omega,
        show (x.toNat * 256 + y.toNat) % 256 = y.toNat from by omega]
      exact ⟨UInt8.ofNat_toNat, UInt8.ofNat_toNat⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, hBEq⟩ :
        ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15,
          k.bytes = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] := by
      cases hB0 : k.bytes with
      | nil => simp [hB0] at hLen
      | cons a0 r0 => cases r0 with | nil => simp [hB0] at hLen | cons a1 r1 =>
        cases r1 with | nil => simp [hB0] at hLen | cons a2 r2 =>
        cases r2 with | nil => simp [hB0] at hLen | cons a3 r3 =>
        cases r3 with | nil => simp [hB0] at hLen | cons a4 r4 =>
        cases r4 with | nil => simp [hB0] at hLen | cons a5 r5 =>
        cases r5 with | nil => simp [hB0] at hLen | cons a6 r6 =>
        cases r6 with | nil => simp [hB0] at hLen | cons a7 r7 =>
        cases r7 with | nil => simp [hB0] at hLen | cons a8 r8 =>
        cases r8 with | nil => simp [hB0] at hLen | cons a9 r9 =>
        cases r9 with | nil => simp [hB0] at hLen | cons a10 r10 =>
        cases r10 with | nil => simp [hB0] at hLen | cons a11 r11 =>
        cases r11 with | nil => simp [hB0] at hLen | cons a12 r12 =>
        cases r12 with | nil => simp [hB0] at hLen | cons a13 r13 =>
        cases r13 with | nil => simp [hB0] at hLen | cons a14 r14 =>
        cases r14 with | nil => simp [hB0] at hLen | cons a15 r15 =>
        cases r15 with
        | nil => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, rfl⟩
        | cons _ _ => simp [hB0] at hLen
    rw [hBEq]
    simp only [vs, hBEq, List.range, List.range.loop, encodeUInt16GroupsBE, readSegment16BE, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
      Nat.reduceMul, Nat.zero_mul, Nat.one_mul]
    have e0 := hPairBE b0 b1; have e1 := hPairBE b2 b3; have e2 := hPairBE b4 b5; have e3 := hPairBE b6 b7
    have e4 := hPairBE b8 b9; have e5 := hPairBE b10 b11; have e6 := hPairBE b12 b13; have e7 := hPairBE b14 b15
    rw [e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2, e6.1, e6.2, e7.1, e7.2]
  change parseTheIpv6TextIntoTheKey (joinBytesSep 58 gs) = some k
  rw [hParse, hBytesEq]
  cases k; simp at hk ⊢; exact hk.symm

theorem parseTheAddress_renderTheAddressKey_v6 {k : AddressKey}
    (hk : k.kind = .ipv6) (hLen : k.bytes.length = 16)
    (hNotMapped : k.bytes.take 12 ≠ theIpv4MappedPrefixBytes)
    {s : List UInt8} (hr : renderTheAddressKey k = some s) :
    parseTheAddress s = some k := by
  have hp6 := parseTheIpv6TextIntoTheKey_renderTheAddressKey hk hLen hr
  simp only [renderTheAddressKey, hk] at hr
  injection hr with hs
  subst hs
  let gs := (List.range 8).map fun i => renderU16Hex (readSegment16BE k.bytes i)
  have hSegLt : ∀ i, readSegment16BE k.bytes i < 65536 := by
    intro i
    simp only [readSegment16BE]
    have h0 : (k.bytes.getD (i * 2) 0).toNat < 256 := (k.bytes.getD (i * 2) 0).toBitVec.isLt
    have h1 : (k.bytes.getD (i * 2 + 1) 0).toNat < 256 := (k.bytes.getD (i * 2 + 1) 0).toBitVec.isLt
    omega
  have hHas58 : (58 : UInt8) ∈ joinBytesSep 58 gs := by
    simp [gs, List.range, List.range.loop, joinBytesSep]
  have hNoV4 : parseTheIpv4TextIntoTheKey (joinBytesSep 58 gs) = none := by
    cases hv4 : parseTheIpv4TextIntoTheKey (joinBytesSep 58 gs) with
    | none => rfl
    | some k4 => exact absurd hHas58 (parseTheIpv4TextIntoTheKey_not_mem_58 hv4)
  have hTrim : trimLeftBytes (joinBytesSep 58 gs) isAsciiBlank = joinBytesSep 58 gs := by
    have p0 := renderU16Hex_props (readSegment16BE k.bytes 0) (hSegLt 0)
    have h0Len := p0.1
    cases h0 : renderU16Hex (readSegment16BE k.bytes 0) with
    | nil => rw [h0] at h0Len; simp at h0Len
    | cons b0 bs0 =>
        have hB : isAsciiBlank b0 = false := (p0.2.2.2.2.1 b0 (by simp [h0])).2.1
        simp [gs, List.range, List.range.loop, joinBytesSep, h0, trimLeftBytes, hB]
  have hNe : (joinBytesSep 58 gs).isEmpty = false := by
    cases hJ : joinBytesSep 58 gs with
    | nil => rw [hJ] at hHas58; simp at hHas58
    | cons _ _ => rfl
  have hNotEqPref : (k.bytes.take 12 == theIpv4MappedPrefixBytes) = false := beq_false_of_ne hNotMapped
  change parseTheAddress (joinBytesSep 58 gs) = some k
  change parseTheIpv6TextIntoTheKey (joinBytesSep 58 gs) = some k at hp6
  simp only [parseTheAddress, hTrim, hNe, Bool.false_eq_true, ↓reduceIte, hNoV4, hp6, hNotEqPref]

theorem checkIfThePeerMayNameTheCaller_empty_fallback (peerAddress : List UInt8) :
    checkIfThePeerMayNameTheCaller [] peerAddress = true ↔
      ∃ k, parseTheAddress peerAddress = some k ∧ checkIfTheAddressIsPublicUnicast k = false := by
  simp only [checkIfThePeerMayNameTheCaller]
  cases hp : parseTheAddress peerAddress with
  | none => simp
  | some k => simp

theorem checkIfThePeerMayNameTheCaller_explicit_list (p : TrustedProxyEntry) (ps : List TrustedProxyEntry)
    (peerAddress : List UInt8) :
    checkIfThePeerMayNameTheCaller (p :: ps) peerAddress = true ↔
      ∃ k, parseTheAddress peerAddress = some k ∧
        ∃ e ∈ p :: ps, checkIfTheAddressIsUnderTheProxyEntry k e = true := by
  simp only [checkIfThePeerMayNameTheCaller]
  cases hp : parseTheAddress peerAddress with
  | none => simp
  | some k => simp

theorem findTheCallerAddress_untrusted_ignores_headers (hasReq trustProxy : Bool)
    (headers : List (List UInt8 × List UInt8)) (proxies : List TrustedProxyEntry)
    (peerAddress : List UInt8)
    (hUntrusted : hasReq = false ∨ trustProxy = false ∨ checkIfThePeerMayNameTheCaller proxies peerAddress = false) :
    findTheCallerAddress hasReq trustProxy headers proxies peerAddress =
      (parseTheAddress peerAddress).getD emptyAddressKey := by
  unfold findTheCallerAddress
  rcases hUntrusted with rfl | rfl | hNo <;> simp [*]

theorem findTheCallerAddress_ignores_duplicate_cf_connecting_ip
    (headers : List (List UInt8 × List UInt8)) (proxies : List TrustedProxyEntry)
    (peerAddress : List UInt8)
    (hDupCf : countAddrHeader headers cfConnectingIpHeaderName ≠ 1)
    (hNoXff : findRightmostPublicXffHeader headers.reverse = none) :
    findTheCallerAddress true true headers proxies peerAddress =
      (parseTheAddress peerAddress).getD emptyAddressKey := by
  unfold findTheCallerAddress
  have hBeq : (countAddrHeader headers cfConnectingIpHeaderName == 1) = false := beq_false_of_ne hDupCf
  split
  · rfl
  · simp [hBeq, hNoXff]

theorem findTheCallerAddress_cf_ignores_nonpublic
    (headers : List (List UInt8 × List UInt8)) (proxies : List TrustedProxyEntry)
    (peerAddress cfVal : List UInt8) {kCf : AddressKey}
    (hTrusted : checkIfThePeerMayNameTheCaller proxies peerAddress = true)
    (hOneCf : countAddrHeader headers cfConnectingIpHeaderName = 1)
    (hGetCf : getAddrHeader headers cfConnectingIpHeaderName = cfVal)
    (hParseCf : parseTheAddress cfVal = some kCf)
    (hPrivCf : checkIfTheAddressIsPublicUnicast kCf = false)
    (hNoXff : findRightmostPublicXffHeader headers.reverse = none) :
    findTheCallerAddress true true headers proxies peerAddress =
      (parseTheAddress peerAddress).getD emptyAddressKey := by
  unfold findTheCallerAddress
  simp [hTrusted, hOneCf, hGetCf, hParseCf, hPrivCf, hNoXff]

theorem findTheCallerAddress_prefers_rightmost_xff_header
    (headers : List (List UInt8 × List UInt8)) (proxies : List TrustedProxyEntry)
    (peerAddress xffName xffVal : List UInt8) {k : AddressKey}
    (hTrusted : checkIfThePeerMayNameTheCaller proxies peerAddress = true)
    (hNoCf : countAddrHeader (headers ++ [(xffName, xffVal)]) cfConnectingIpHeaderName ≠ 1)
    (hXffName : eqAsciiIgnoreCase xffName xForwardedForHeaderName = true)
    (hValNe : xffVal ≠ [])
    (hRight : getTheRightmostPublicAddressFromTheForwardeds xffVal = some k) :
    findTheCallerAddress true true (headers ++ [(xffName, xffVal)]) proxies peerAddress = k := by
  unfold findTheCallerAddress
  have hBeq : (countAddrHeader (headers ++ [(xffName, xffVal)]) cfConnectingIpHeaderName == 1) = false :=
    beq_false_of_ne hNoCf
  have hEmptyF : xffVal.isEmpty = false := by
    cases xffVal with | nil => contradiction | cons _ _ => rfl
  simp [hTrusted, hBeq, findRightmostPublicXffHeader, hXffName, hEmptyF, hRight]

/-! ## Part 4: Conformance & Adversarial Test Vectors -/

section Vectors

open HttpServerSpec.Emit

structure ParseVector where
  input : List UInt8
  expected : Option AddressKey
  deriving Repr

structure PublicUnicastVector where
  key : AddressKey
  expected : Bool
  deriving Repr

structure BucketKeyVector where
  caller : AddressKey
  expected : AddressKey
  deriving Repr

structure ProxyParseVector where
  input : List UInt8
  expected : Option TrustedProxyEntry
  deriving Repr

structure ProxyMatchVector where
  addr : AddressKey
  proxy : TrustedProxyEntry
  expected : Bool
  deriving Repr

def joinByteLists (sep : UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => x ++ [sep] ++ joinByteLists sep xs

def pad16 (bs : List UInt8) : List UInt8 :=
  (bs ++ List.replicate 16 0).take 16

def mkV4Key (a b c d : UInt8) : AddressKey :=
  { bytes := pad16 [a, b, c, d], kind := .ipv4 }

def mkV6Key (bs : List UInt8) : AddressKey :=
  { bytes := pad16 bs, kind := .ipv6 }

def ipv4CuratedStrings : List String :=
  [ "", "0", "0.0.0", "0.0.0.0", "0.0.0.0.0", "1.2.3.4", "10.0.0.1", "127.0.0.1"
  , "192.168.1.1", "255.255.255.255", "100.64.0.1", "256.0.0.1", "0.256.0.0"
  , "0.0.0.256", "999.999.999.999", "01.2.3.4", "1.02.3.4", "1.2.00.4", "1.2.3.09"
  , "00.0.0.0", "+1.2.3.4", "-1.2.3.4", "1.+2.3.4", " 1.2.3.4", "1.2.3.4 "
  , "1. 2.3.4", "\t1.2.3.4", ".1.2.3.4", "1.2.3.4.", "1..2.3", "1.2..4", "..."
  , "1.2.3.4a", "1.2.3.4/24", "1.2.3.4:80", "0x7f.0.0.1", "1234567890.1.2.3"
  , "4294967296.0.0.1", "::1", "::ffff:1.2.3.4"
  ]

def ipv4CuratedRaw : List (List UInt8) :=
  [ [49, 46, 50, 46, 51, 46, 52, 0]
  , [0, 49, 46, 50, 46, 51, 46, 52]
  , [49, 46, 50, 46, 51, 46, 0, 52]
  ]

def ipv4OctetPool : List String := ["0", "1", "00", "01", "255", "256", ""]
def ipv4TailPool : List String := ["0", "9", "01", "a", " "]

def ipv4ExhaustiveInputs : List (List UInt8) :=
  let fourOctets :=
    ipv4OctetPool.flatMap fun o1 =>
      ipv4OctetPool.flatMap fun o2 =>
        ipv4TailPool.map fun o4 =>
          bytesOf (o1 ++ "." ++ o2 ++ ".0." ++ o4)
  let shortAlphabet : List UInt8 := [48, 46, 97] -- '0', '.', 'a'
  let len1 := shortAlphabet.map fun c1 => [c1]
  let len2 := shortAlphabet.flatMap fun c1 => shortAlphabet.map fun c2 => [c1, c2]
  let len3 := shortAlphabet.flatMap fun c1 => shortAlphabet.flatMap fun c2 =>
    shortAlphabet.map fun c3 => [c1, c2, c3]
  fourOctets ++ len1 ++ len2 ++ len3

def ipv4ParseVectors : List ParseVector :=
  let inputs := (ipv4CuratedStrings.map bytesOf) ++ ipv4CuratedRaw ++ ipv4ExhaustiveInputs
  inputs.map fun bs => { input := bs, expected := parseTheIpv4TextIntoTheKey bs }

def ipv6CuratedStrings : List String :=
  [ "", ":", "::", ":::", "::1", "1::", "::1::2", ":1:2:3:4:5:6:7", "1:2:3:4:5:6:7:"
  , "1:2:3:4:5:6:7", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8:9", "fe80::1", "2001:db8::1"
  , "2001:0db8:0000:0000:0000:0000:0000:0001", "2001:db8:85a3::8a2e:370:7334"
  , "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff", "ABCD:ef01:2345:6789:0:1:2:3"
  , "0001:0002:0003:0004:0005:0006:0007:0008", "1:2:3:4:5:6:7::", "::1:2:3:4:5:6:7"
  , "12345::1", "1::12345", "1::g", "0x1::1", "1_2::1", " 2001:db8::1", "2001:db8::1 ", "1:2:3::4:5:6:7:8"
  , "::ffff:192.0.2.128", "::ffff:0.0.0.0", "::ffff:255.255.255.255", "::ffff:256.0.0.1"
  , "::ffff:01.0.0.1", "::ffff:1.2.3", "::ffff:1.2.3.4:5", "::ffff:1.2.3.4::"
  , "64:ff9b::192.0.2.33", "1:2:3:4:5:6:192.0.2.1", "::192.0.2.1"
  , "1:2:3:4:5:6:7:1.2.3.4", "1:2:3:4:5:6::1.2.3.4", "1:2:3:4:5::1.2.3.4"
  , "fe80::1%eth0", "[::1]", "0.0.0.0", "2001:db8::/32"
  ]

def ipv6HalfPool : List String := ["", "0", "1", "ffff", "12345", "1.2.3.4"]

def ipv6ExhaustiveInputs : List (List UInt8) :=
  let compressedPairs :=
    ipv6HalfPool.flatMap fun a =>
      ipv6HalfPool.map fun b =>
        bytesOf (a ++ "::" ++ b)
  let shortAlphabet : List UInt8 := [48, 102, 58, 46] -- '0', 'f', ':', '.'
  let len1 := shortAlphabet.map fun c1 => [c1]
  let len2 := shortAlphabet.flatMap fun c1 => shortAlphabet.map fun c2 => [c1, c2]
  let len3 := shortAlphabet.flatMap fun c1 => shortAlphabet.flatMap fun c2 =>
    shortAlphabet.map fun c3 => [c1, c2, c3]
  compressedPairs ++ len1 ++ len2 ++ len3

def ipv6ParseVectors : List ParseVector :=
  let inputs :=
    (ipv6CuratedStrings.map bytesOf) ++ [[58, 58, 49, 0]] ++ ipv6ExhaustiveInputs
  inputs.map fun bs => { input := bs, expected := parseTheIpv6TextIntoTheKey bs }

def parseAddressCuratedStrings : List String :=
  [ "", " ", "\t", "  \t ", "127.0.0.1", " 127.0.0.1", "\t127.0.0.1", "127.0.0.1 "
  , "127.0.0.1\t", "\n127.0.0.1", "::1", " ::1", "\t::1", "::1 ", " ::ffff:192.0.2.128"
  , "::ffff:0.0.0.0", "::ffff:255.255.255.255", "::FFFF:10.0.0.1", "::ffff:0a00:0001"
  , "0:0:0:0:0:ffff:0a00:0001", "::ffff:256.0.0.1", "::ffff:192.0.2.128 "
  , "[::1]", "1.2.3.4:443", "fe80::1", "2001:4860:4860::8888", "0x1::1", "1_2::1", "not-an-ip"
  ]

def parseAddressVectors : List ParseVector :=
  let wsPrefixes := ["", " ", "\t"]
  let wsBodies := ["10.0.0.1", "::1", "::ffff:8.8.8.8", "fe80::1", "01.0.0.1", "bad"]
  let wsSuffixes := ["", " "]
  let grid :=
    wsPrefixes.flatMap fun p =>
      wsBodies.flatMap fun b =>
        wsSuffixes.map fun s => bytesOf (p ++ b ++ s)
  let inputs := (parseAddressCuratedStrings.map bytesOf) ++ [[32, 49, 46, 50, 46, 51, 46, 52, 0]] ++ grid
  inputs.map fun bs => { input := bs, expected := parseTheAddress bs }

def publicUnicastV4Boundaries : List (UInt8 × UInt8 × UInt8 × UInt8) :=
  [ (0, 0, 0, 0), (0, 255, 255, 255), (1, 0, 0, 0), (1, 1, 1, 1)
  , (9, 255, 255, 255), (10, 0, 0, 0), (10, 255, 255, 255), (11, 0, 0, 0)
  , (100, 63, 255, 255), (100, 64, 0, 0), (100, 127, 255, 255), (100, 128, 0, 0)
  , (126, 255, 255, 255), (127, 0, 0, 0), (127, 255, 255, 255), (128, 0, 0, 0)
  , (169, 253, 255, 255), (169, 254, 0, 0), (169, 254, 255, 255), (169, 255, 0, 0)
  , (172, 15, 255, 255), (172, 16, 0, 0), (172, 31, 255, 255), (172, 32, 0, 0)
  , (192, 0, 0, 1), (192, 0, 1, 255), (192, 0, 2, 0), (192, 0, 2, 255), (192, 0, 3, 0)
  , (192, 167, 255, 255), (192, 168, 0, 0), (192, 168, 255, 255), (192, 169, 0, 0)
  , (198, 18, 0, 1), (198, 51, 99, 255), (198, 51, 100, 0), (198, 51, 100, 255), (198, 51, 101, 0)
  , (203, 0, 112, 255), (203, 0, 113, 0), (203, 0, 113, 255), (203, 0, 114, 0)
  , (223, 255, 255, 255), (224, 0, 0, 0), (239, 255, 255, 255), (240, 0, 0, 0), (255, 255, 255, 255)
  ]

def publicUnicastKeys : List AddressKey :=
  let v4Curated := publicUnicastV4Boundaries.map fun (a, b, c, d) => mkV4Key a b c d
  let cgnatSweep :=
    (List.range 72).map fun i => mkV4Key 100 (UInt8.ofNat (60 + i)) 0 1
  let rfc1918Sweep :=
    (List.range 22).map fun i => mkV4Key 172 (UInt8.ofNat (14 + i)) 0 1
  let v6Curated : List AddressKey :=
    [ mkV6Key (List.replicate 16 0)
    , mkV6Key (List.replicate 15 0 ++ [1])
    , mkV6Key [0, 0, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x12, 0x34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x00, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x0d, 0xb7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x0d, 0xb8, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x0d, 0xb9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0x20, 0x01, 0x48, 0x60, 0x48, 0x60, 0, 0, 0, 0, 0, 0, 0, 0, 0x88, 0x88]
    , mkV6Key [0x20, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfb, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfc, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfd, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0x7f, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0xbf, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0xc0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xfe, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xff, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    ]
  let emptyKeys : List AddressKey :=
    [ { bytes := pad16 [], kind := .empty }
    , { bytes := pad16 [8, 8, 8, 8], kind := .empty }
    ]
  v4Curated ++ cgnatSweep ++ rfc1918Sweep ++ v6Curated ++ emptyKeys

def publicUnicastVectors : List PublicUnicastVector :=
  publicUnicastKeys.map fun k => { key := k, expected := checkIfTheAddressIsPublicUnicast k }

def bucketKeyInputs : List AddressKey :=
  [ { bytes := pad16 [], kind := .empty }
  , { bytes := pad16 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16], kind := .empty }
  , mkV4Key 8 8 8 8
  , { bytes := [8, 8, 8, 8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], kind := .ipv4 }
  , mkV6Key [0x20, 0x01, 0x0d, 0xb8, 0x11, 0x22, 0x33, 0x44, 0, 0, 0, 0, 0, 0, 0, 1]
  , mkV6Key [0x20, 0x01, 0x0d, 0xb8, 0x11, 0x22, 0x33, 0x44, 0xff, 0xee, 0xdd, 0xcc, 0xbb, 0xaa, 0x99, 0x88]
  , mkV6Key [0xfe, 0x80, 0, 0, 0, 0, 0, 0, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0]
  , mkV6Key (List.replicate 16 0xff)
  ] ++
  ((List.range 8).map fun i =>
    mkV6Key [0x26, 0x06, 0x47, 0x00, 0x47, 0x00, 0, UInt8.ofNat i,
      0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x01, UInt8.ofNat (i + 1)])

def bucketKeyVectors : List BucketKeyVector :=
  bucketKeyInputs.map fun k => { caller := k, expected := buildTheBucketKey k }

def proxyParseCuratedStrings : List String :=
  [ "", "/", "/24", "10.0.0.1", "10.0.0.0/8", "10.0.0.1/0", "10.0.0.1/1", "10.0.0.1/7"
  , "10.0.0.1/24", "10.0.0.1/31", "10.0.0.1/32", "10.0.0.1/33", "10.0.0.1/128"
  , "10.0.0.1/-1", "10.0.0.1/+24", "10.0.0.1/024", "10.0.0.1/", "10.0.0.1/24 "
  , "10.0.0.1/abc", "10.0.0.1/8/8", " 10.0.0.1/24", "10.0.0.1 /24", "999.0.0.1/24"
  , "::1", "::/0", "2001:db8::/32", "2001:db8::/64", "2001:db8::/127", "2001:db8::/128"
  , "2001:db8::/129", "2001:db8::/+64", "2001:db8::/-1", "2001:db8::/"
  , "::ffff:203.0.113.0/24", "::ffff:203.0.113.0/120"
  ]

def proxyParseVectors : List ProxyParseVector :=
  let prefixSweepV4 := ["0", "8", "16", "24", "32", "33", "+8", "08", "-1", ""]
  let gridV4 :=
    prefixSweepV4.map fun p => bytesOf ("192.168.1.0/" ++ p)
  let gridV6 :=
    ["0", "64", "128", "129", "+64", "-1", ""].map fun p => bytesOf ("fd00::/" ++ p)
  let inputs := (proxyParseCuratedStrings.map bytesOf) ++ gridV4 ++ gridV6
  inputs.map fun bs => { input := bs, expected := readOneTrustedProxyEntry bs }

def flipBitAt (bs : List UInt8) (bitIdx : Nat) : List UInt8 :=
  let byteIdx := bitIdx / 8
  let mask := UInt8.ofNat (Nat.shiftLeft 1 (7 - bitIdx % 8))
  bs.mapIdx fun idx b => if idx == byteIdx then b ^^^ mask else b

def proxyMatchVectors : List ProxyMatchVector :=
  let v4Base := pad16 [172, 16, 42, 99]
  let v4Prefixes : List Nat := [0, 1, 7, 8, 9, 15, 16, 24, 25, 31, 32]
  let v4Vectors := v4Prefixes.flatMap fun p =>
    let proxy : TrustedProxyEntry := { bytes := v4Base, kind := .ipv4, prefixBitCount := p }
    let exact : AddressKey := { bytes := v4Base, kind := .ipv4 }
    let baseCases := [{ addr := exact, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry exact proxy }]
    let flipInside :=
      if p > 0 then
        let kIn : AddressKey := { bytes := flipBitAt v4Base (p - 1), kind := .ipv4 }
        [{ addr := kIn, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry kIn proxy }]
      else []
    let flipOutside :=
      if p < 32 then
        let kOut : AddressKey := { bytes := flipBitAt v4Base p, kind := .ipv4 }
        [{ addr := kOut, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry kOut proxy }]
      else []
    baseCases ++ flipInside ++ flipOutside
  let v6Base := pad16 [0x20, 0x01, 0x0d, 0xb8, 0xaa, 0xbb, 0xcc, 0xdd, 0x12, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0]
  let v6Prefixes : List Nat := [0, 1, 7, 8, 9, 32, 63, 64, 65, 127, 128]
  let v6Vectors := v6Prefixes.flatMap fun p =>
    let proxy : TrustedProxyEntry := { bytes := v6Base, kind := .ipv6, prefixBitCount := p }
    let exact : AddressKey := { bytes := v6Base, kind := .ipv6 }
    let baseCases := [{ addr := exact, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry exact proxy }]
    let flipInside :=
      if p > 0 then
        let kIn : AddressKey := { bytes := flipBitAt v6Base (p - 1), kind := .ipv6 }
        [{ addr := kIn, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry kIn proxy }]
      else []
    let flipOutside :=
      if p < 128 then
        let kOut : AddressKey := { bytes := flipBitAt v6Base p, kind := .ipv6 }
        [{ addr := kOut, proxy := proxy, expected := checkIfTheAddressIsUnderTheProxyEntry kOut proxy }]
      else []
    baseCases ++ flipInside ++ flipOutside
  let crossKind : List ProxyMatchVector :=
    [ { addr := { bytes := v4Base, kind := .ipv4 }
      , proxy := { bytes := v4Base, kind := .ipv6, prefixBitCount := 0 }
      , expected := false }
    , { addr := { bytes := v6Base, kind := .ipv6 }
      , proxy := { bytes := v6Base, kind := .ipv4, prefixBitCount := 0 }
      , expected := false }
    , { addr := { bytes := pad16 [], kind := .empty }
      , proxy := { bytes := v4Base, kind := .ipv4, prefixBitCount := 0 }
      , expected := false }
    ]
  v4Vectors ++ v6Vectors ++ crossKind

def xffCuratedStrings : List String :=
  [ "", "   ", ",", ",,", " , \t , "
  , "8.8.8.8", "10.0.0.1", "127.0.0.1, ::1, fe80::1"
  , "1.1.1.1, 8.8.8.8", "1.1.1.1, 10.0.0.1", "8.8.8.8, 100.64.0.1, 172.16.0.1"
  , "8.8.8.8, garbage, 192.168.1.1", " 203.0.113.9, 1.1.1.1 , 10.0.0.1 "
  , "1.1.1.1, \t 2001:4860:4860::8888 \t, fc00::1"
  , "::ffff:8.8.8.8, 10.0.0.1", "1.1.1.1, ::ffff:10.0.0.1"
  , "1.1.1.1, 2001:db8::1", ", , 8.8.4.4 , , "
  , "198.51.100.1, 224.0.0.1", "999.999.999.999, 8.8.8.8"
  , "8.8.8.8, 1.1.1.1 ,", "8.8.8.8, \n1.1.1.1"
  ]

def xffAtomPool : List String := ["8.8.8.8", "10.0.0.1", "2001:4860::1", "bad"]

def xffExhaustiveInputs : List (List UInt8) :=
  let pairs :=
    xffAtomPool.flatMap fun a =>
      xffAtomPool.map fun b =>
        bytesOf (a ++ ", " ++ b)
  let triples :=
    xffAtomPool.flatMap fun a =>
      xffAtomPool.flatMap fun b =>
        xffAtomPool.map fun c =>
          bytesOf (a ++ ", " ++ b ++ ", " ++ c)
  pairs ++ triples

def xffVectors : List ParseVector :=
  let inputs := (xffCuratedStrings.map bytesOf) ++ xffExhaustiveInputs
  inputs.map fun bs =>
    { input := bs, expected := getTheRightmostPublicAddressFromTheForwardeds bs }

structure RenderKeyVector where
  key : AddressKey
  expected : Option (List UInt8)
  deriving Repr

def renderKeyVectors : List RenderKeyVector :=
  let ks : List AddressKey :=
    [ emptyAddressKey
    , mkV4Key 0 0 0 0
    , mkV4Key 127 0 0 1
    , mkV4Key 203 0 113 9
    , mkV4Key 255 255 255 255
    , mkV6Key (List.replicate 16 0)
    , mkV6Key (List.replicate 15 0 ++ [1])
    , mkV6Key [0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
    , mkV6Key [0xff, 0xff, 0, 1, 0xab, 0xcd, 0x12, 0x34, 0x00, 0x0f, 0x01, 0x00, 0, 0, 0, 0xff]
    ]
  ks.map fun k => { key := k, expected := renderTheAddressKey k }

structure PeerMayNameVector where
  proxyText : List UInt8
  peerText : List UInt8
  expected : Bool
  deriving Repr

def peerMayNameVectors : List PeerMayNameVector :=
  let rows : List (String × String) :=
    [ ("", "127.0.0.1"), ("", "::1"), ("", "10.0.0.1"), ("", "8.8.8.8"), ("", "bad")
    , ("10.0.0.0/8", "10.20.30.40"), ("10.0.0.0/8", "127.0.0.1"), ("10.0.0.0/8", "8.8.8.8")
    , ("2001:db8::/32", "2001:db8::1"), ("2001:db8::/32", "2001:db9::1")
    ]
  rows.map fun (p, peer) =>
    let proxies := if p.isEmpty then [] else
      match readOneTrustedProxyEntry (bytesOf p) with
      | some e => [e]
      | none => []
    { proxyText := bytesOf p, peerText := bytesOf peer,
      expected := checkIfThePeerMayNameTheCaller proxies (bytesOf peer) }

structure CallerAddressVector where
  hasRequest : Bool
  trustProxy : Bool
  proxyText : List UInt8
  peerText : List UInt8
  h1Name : List UInt8
  h1Val : List UInt8
  h2Name : List UInt8
  h2Val : List UInt8
  expected : AddressKey
  deriving Repr

def callerAddressVectors : List CallerAddressVector :=
  let rawCases : List (Bool × Bool × String × String × String × String × String × String) :=
    [ (true, false, "", "8.8.8.8", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9")
    , (true, true, "", "8.8.8.8", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9")
    , (true, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "X-Forwarded-For", "9.9.9.9")
    , (true, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "CF-Connecting-IP", "8.8.8.8")
    , (true, true, "", "127.0.0.1", "CF-Connecting-IP", "10.0.0.1", "X-Forwarded-For", "9.9.9.9")
    , (true, true, "", "127.0.0.1", "X-Forwarded-For", "1.1.1.1", "X-Forwarded-For", "8.8.4.4, 10.0.0.2")
    , (true, true, "10.0.0.0/8", "10.0.0.5", "CF-Connecting-IP", "1.1.1.1", "CF-Connecting-IP", "9.9.9.9")
    , (true, true, "10.0.0.0/8", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "", "")
    , (false, true, "", "127.0.0.1", "CF-Connecting-IP", "1.1.1.1", "", "")
    ]
  rawCases.map fun (hr, tp, p, peer, n1, v1, n2, v2) =>
    let proxies := if p.isEmpty then [] else
      match readOneTrustedProxyEntry (bytesOf p) with
      | some e => [e]
      | none => []
    let hdrs :=
      (if n1.isEmpty then [] else [(bytesOf n1, bytesOf v1)]) ++
      (if n2.isEmpty then [] else [(bytesOf n2, bytesOf v2)])
    { hasRequest := hr, trustProxy := tp, proxyText := bytesOf p, peerText := bytesOf peer,
      h1Name := bytesOf n1, h1Val := bytesOf v1, h2Name := bytesOf n2, h2Val := bytesOf v2,
      expected := findTheCallerAddress hr tp hdrs proxies (bytesOf peer) }

def totalVectorCount : Nat :=
  ipv4ParseVectors.length + ipv6ParseVectors.length + parseAddressVectors.length +
  publicUnicastVectors.length + bucketKeyVectors.length + proxyParseVectors.length +
  proxyMatchVectors.length + xffVectors.length +
  renderKeyVectors.length + peerMayNameVectors.length + callerAddressVectors.length

end Vectors

/-! ## Part 5: C3 Conformance Test Emission -/

section Codegen

open HttpServerSpec.Emit

private def c3Kind (k : AddressKind) : String :=
  match k with
  | .empty => "AddressKind.EMPTY"
  | .ipv4 => "AddressKind.IPV4"
  | .ipv6 => "AddressKind.IPV6"

private def c3ByteArray16 (bs : List UInt8) : String :=
  let padded := (bs ++ List.replicate 16 0).take 16
  "{ " ++ String.intercalate ", " (padded.map fun b => toString b.toNat) ++ " }"

private def c3AddressKeyFields (k? : Option AddressKey) : String × String × String :=
  match k? with
  | none => ("false", "AddressKind.EMPTY", c3ByteArray16 [])
  | some k => ("true", c3Kind k.kind, c3ByteArray16 k.bytes)

private def renderParseVector (v : ParseVector) : String :=
  let (okStr, kindStr, bytesStr) := c3AddressKeyFields v.expected
  "    { " ++ c3Bytes v.input ++ ", " ++ okStr ++ ", " ++ kindStr ++ ", " ++ bytesStr ++ " }"

private def renderPublicUnicastVector (v : PublicUnicastVector) : String :=
  "    { " ++ c3Kind v.key.kind ++ ", " ++ c3ByteArray16 v.key.bytes ++ ", " ++ c3Bool v.expected ++ " }"

private def renderBucketKeyVector (v : BucketKeyVector) : String :=
  "    { " ++ c3Kind v.caller.kind ++ ", " ++ c3ByteArray16 v.caller.bytes ++ ", " ++
    c3Kind v.expected.kind ++ ", " ++ c3ByteArray16 v.expected.bytes ++ " }"

private def renderProxyParseVector (v : ProxyParseVector) : String :=
  match v.expected with
  | none =>
      "    { " ++ c3Bytes v.input ++ ", false, AddressKind.EMPTY, " ++ c3ByteArray16 [] ++ ", 0 }"
  | some p =>
      "    { " ++ c3Bytes v.input ++ ", true, " ++ c3Kind p.kind ++ ", " ++
        c3ByteArray16 p.bytes ++ ", " ++ toString p.prefixBitCount ++ " }"

private def renderProxyMatchVector (v : ProxyMatchVector) : String :=
  "    { " ++ c3Kind v.addr.kind ++ ", " ++ c3ByteArray16 v.addr.bytes ++ ", " ++
    c3Kind v.proxy.kind ++ ", " ++ c3ByteArray16 v.proxy.bytes ++ ", " ++
    toString v.proxy.prefixBitCount ++ ", " ++ c3Bool v.expected ++ " }"

private def renderArray {α : Type} (tyName constName : String) (vecs : List α)
    (renderOne : α → String) : String :=
  "const " ++ tyName ++ "[" ++ toString vecs.length ++ "] " ++ constName ++ " =\n{\n" ++
  String.intercalate ",\n" (vecs.map renderOne) ++ "\n};\n\n"

private def generatedHeader : String :=
  "module foundation::http;\n\nimport std::core::test;\n\n" ++
  "struct LeanAddressesParseVec\n{\n" ++
  "    String input;\n" ++
  "    bool expected_ok;\n" ++
  "    AddressKind expected_kind;\n" ++
  "    char[16] expected_bytes;\n" ++
  "}\n\n" ++
  "struct LeanAddressesPublicVec\n{\n" ++
  "    AddressKind kind;\n" ++
  "    char[16] address_bytes;\n" ++
  "    bool expected_public;\n" ++
  "}\n\n" ++
  "struct LeanAddressesBucketVec\n{\n" ++
  "    AddressKind caller_kind;\n" ++
  "    char[16] caller_bytes;\n" ++
  "    AddressKind expected_kind;\n" ++
  "    char[16] expected_bytes;\n" ++
  "}\n\n" ++
  "struct LeanAddressesProxyParseVec\n{\n" ++
  "    String input;\n" ++
  "    bool expected_ok;\n" ++
  "    AddressKind expected_kind;\n" ++
  "    char[16] expected_bytes;\n" ++
  "    int expected_prefix_bits;\n" ++
  "}\n\n" ++
  "struct LeanAddressesProxyMatchVec\n{\n" ++
  "    AddressKind addr_kind;\n" ++
  "    char[16] addr_bytes;\n" ++
  "    AddressKind proxy_kind;\n" ++
  "    char[16] proxy_bytes;\n" ++
  "    int prefix_bit_count;\n" ++
  "    bool expected_match;\n" ++
  "}\n\n" ++
  "struct LeanAddressesRenderVec\n{\n" ++
  "    AddressKind kind;\n" ++
  "    char[16] address_bytes;\n" ++
  "    bool expected_ok;\n" ++
  "    String expected_text;\n" ++
  "}\n\n" ++
  "struct LeanAddressesPeerMayNameVec\n{\n" ++
  "    String proxy_text;\n" ++
  "    String peer_text;\n" ++
  "    bool expected_allowed;\n" ++
  "}\n\n" ++
  "struct LeanAddressesCallerVec\n{\n" ++
  "    bool has_request;\n" ++
  "    bool trust_proxy;\n" ++
  "    String proxy_text;\n" ++
  "    String peer_text;\n" ++
  "    String h1_name;\n" ++
  "    String h1_value;\n" ++
  "    String h2_name;\n" ++
  "    String h2_value;\n" ++
  "    AddressKind expected_kind;\n" ++
  "    char[16] expected_bytes;\n" ++
  "}\n\n"

private def checkParseLoopBody (fnName arrName label : String) : String :=
  "fn void test_lean_addresses_" ++ label ++ "() @test\n{\n" ++
  "    foreach (idx, v : " ++ arrName ++ ")\n    {\n" ++
  "        AddressKey? actual = " ++ fnName ++ "(v.input);\n" ++
  "        if (v.expected_ok)\n        {\n" ++
  "            if (try actual_key = actual)\n            {\n" ++
  "                test::@check(actual_key.kind == v.expected_kind, \"" ++ label ++ " kind mismatch at vector %d\", (int)idx);\n" ++
  "                foreach (b_idx, eb : v.expected_bytes)\n                {\n" ++
  "                    test::@check(actual_key.address_bytes[b_idx] == eb, \"" ++ label ++ " byte mismatch at vector %d\", (int)idx);\n" ++
  "                }\n" ++
  "            }\n            else\n            {\n" ++
  "                test::@check(false, \"" ++ label ++ " expected ok at vector %d\", (int)idx);\n" ++
  "            }\n" ++
  "        }\n        else\n        {\n" ++
  "            if (try actual)\n            {\n" ++
  "                test::@check(false, \"" ++ label ++ " expected error at vector %d\", (int)idx);\n" ++
  "            }\n" ++
  "        }\n" ++
  "    }\n}\n\n"

private def generatedTests : String :=
  checkParseLoopBody "parse_the_ipv4_text_into_the_key" "LEAN_ADDRESSES_IPV4_VECTORS" "ipv4_parse" ++
  checkParseLoopBody "parse_the_ipv6_text_into_the_key" "LEAN_ADDRESSES_IPV6_VECTORS" "ipv6_parse" ++
  checkParseLoopBody "parse_the_address" "LEAN_ADDRESSES_PARSE_ADDR_VECTORS" "parse_address" ++
  "fn void test_lean_addresses_public_unicast() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_PUBLIC_VECTORS)\n    {\n" ++
  "        AddressKey key = {\n            .address_bytes = v.address_bytes,\n            .kind = v.kind,\n        };\n" ++
  "        bool actual = check_if_the_address_is_public_unicast(&key);\n" ++
  "        test::@check(actual == v.expected_public, \"public_unicast mismatch at vector %d\", (int)idx);\n" ++
  "    }\n}\n\n" ++
  "fn void test_lean_addresses_bucket_key() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_BUCKET_VECTORS)\n    {\n" ++
  "        AddressKey caller = {\n            .address_bytes = v.caller_bytes,\n            .kind = v.caller_kind,\n        };\n" ++
  "        AddressKey actual;\n" ++
  "        build_the_bucket_key(&caller, &actual);\n" ++
  "        test::@check(actual.kind == v.expected_kind, \"bucket_key kind mismatch at vector %d\", (int)idx);\n" ++
  "        foreach (b_idx, eb : v.expected_bytes)\n        {\n" ++
  "            test::@check(actual.address_bytes[b_idx] == eb, \"bucket_key byte mismatch at vector %d\", (int)idx);\n" ++
  "        }\n" ++
  "    }\n}\n\n" ++
  "fn void test_lean_addresses_proxy_parse() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_PROXY_PARSE_VECTORS)\n    {\n" ++
  "        the_trusted_proxy_entrys.clear();\n" ++
  "        bool ok = read_one_trusted_proxy_entry(v.input);\n" ++
  "        test::@check(ok == v.expected_ok, \"proxy_parse ok mismatch at vector %d\", (int)idx);\n" ++
  "        if (ok)\n        {\n" ++
  "            int entry_count = 0;\n" ++
  "            foreach (entry : the_trusted_proxy_entrys)\n            {\n" ++
  "                entry_count += 1;\n" ++
  "                test::@check(entry.kind == v.expected_kind, \"proxy_parse kind mismatch at vector %d\", (int)idx);\n" ++
  "                test::@check(entry.prefix_bit_count == v.expected_prefix_bits, \"proxy_parse prefix mismatch at vector %d\", (int)idx);\n" ++
  "                foreach (b_idx, eb : v.expected_bytes)\n                {\n" ++
  "                    test::@check(entry.address_bytes[b_idx] == eb, \"proxy_parse byte mismatch at vector %d\", (int)idx);\n" ++
  "                }\n" ++
  "            }\n" ++
  "            test::@check(entry_count == 1, \"proxy_parse count mismatch at vector %d\", (int)idx);\n" ++
  "        }\n" ++
  "    }\n" ++
  "    the_trusted_proxy_entrys.clear();\n" ++
  "}\n\n" ++
  "fn void test_lean_addresses_proxy_match() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_PROXY_MATCH_VECTORS)\n    {\n" ++
  "        AddressKey addr = {\n            .address_bytes = v.addr_bytes,\n            .kind = v.addr_kind,\n        };\n" ++
  "        TrustedProxyEntry proxy = {\n            .address_bytes = v.proxy_bytes,\n            .kind = v.proxy_kind,\n            .prefix_bit_count = v.prefix_bit_count,\n        };\n" ++
  "        bool actual = check_if_the_address_is_under_the_proxy_entry(&addr, &proxy);\n" ++
  "        test::@check(actual == v.expected_match, \"proxy_match mismatch at vector %d\", (int)idx);\n" ++
  "    }\n}\n\n" ++
  checkParseLoopBody "get_the_rightmost_public_address_from_the_forwardeds" "LEAN_ADDRESSES_XFF_VECTORS" "xff_rightmost_public" ++
  "fn void test_lean_addresses_render_key() @test\n{\n" ++
  "    @pool()\n    {\n" ++
  "        foreach (idx, v : LEAN_ADDRESSES_RENDER_VECTORS)\n        {\n" ++
  "            AddressKey key = {\n                .address_bytes = v.address_bytes,\n                .kind = v.kind,\n            };\n" ++
  "            String? rendered = render_the_address_key(tmem, &key);\n" ++
  "            if (v.expected_ok)\n            {\n" ++
  "                if (try actual_text = rendered)\n                {\n" ++
  "                    test::@check(actual_text == v.expected_text, \"render_key text mismatch at vector %d\", (int)idx);\n" ++
  "                }\n                else\n                {\n" ++
  "                    test::@check(false, \"render_key expected ok at vector %d\", (int)idx);\n" ++
  "                }\n" ++
  "            }\n            else\n            {\n" ++
  "                if (try rendered)\n                {\n" ++
  "                    test::@check(false, \"render_key expected error at vector %d\", (int)idx);\n" ++
  "                }\n" ++
  "            }\n" ++
  "        }\n    };\n}\n\n" ++
  "fn void test_lean_addresses_peer_may_name() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_PEER_MAY_NAME_VECTORS)\n    {\n" ++
  "        the_trusted_proxy_entrys.clear();\n" ++
  "        if (v.proxy_text.len > 0)\n        {\n" ++
  "            test::@check(read_one_trusted_proxy_entry(v.proxy_text), \"peer_may_name setup proxy parse at vector %d\", (int)idx);\n" ++
  "        }\n" ++
  "        bool actual = check_if_the_peer_may_name_the_caller(v.peer_text);\n" ++
  "        test::@check(actual == v.expected_allowed, \"peer_may_name mismatch at vector %d\", (int)idx);\n" ++
  "    }\n    the_trusted_proxy_entrys.clear();\n}\n\n" ++
  "fn void test_lean_addresses_caller_address() @test\n{\n" ++
  "    foreach (idx, v : LEAN_ADDRESSES_CALLER_VECTORS)\n    {\n" ++
  "        the_trusted_proxy_entrys.clear();\n" ++
  "        if (v.proxy_text.len > 0)\n        {\n" ++
  "            test::@check(read_one_trusted_proxy_entry(v.proxy_text), \"caller setup proxy parse at vector %d\", (int)idx);\n" ++
  "        }\n" ++
  "        HeaderPair[2] pairs;\n        int pair_count = 0;\n" ++
  "        if (v.h1_name.len > 0)\n        {\n            pairs[pair_count] = { .name = v.h1_name, .header_value = v.h1_value };\n            pair_count += 1;\n        }\n" ++
  "        if (v.h2_name.len > 0)\n        {\n            pairs[pair_count] = { .name = v.h2_name, .header_value = v.h2_value };\n            pair_count += 1;\n        }\n" ++
  "        Request request = { .header_pairs = pairs[:pair_count] };\n" ++
  "        Request* req_ptr = null;\n" ++
  "        if (v.has_request)\n        {\n            req_ptr = &request;\n        }\n" ++
  "        AddressKey actual = find_the_caller_address(v.trust_proxy, req_ptr, v.peer_text);\n" ++
  "        test::@check(actual.kind == v.expected_kind, \"caller kind mismatch at vector %d\", (int)idx);\n" ++
  "        foreach (b_idx, eb : v.expected_bytes)\n        {\n" ++
  "            test::@check(actual.address_bytes[b_idx] == eb, \"caller byte mismatch at vector %d\", (int)idx);\n" ++
  "        }\n" ++
  "    }\n    the_trusted_proxy_entrys.clear();\n}\n\n"

private def renderRenderKeyVector (v : RenderKeyVector) : String :=
  match v.expected with
  | none => "    { " ++ c3Kind v.key.kind ++ ", " ++ c3ByteArray16 v.key.bytes ++ ", false, \"\" }"
  | some txt => "    { " ++ c3Kind v.key.kind ++ ", " ++ c3ByteArray16 v.key.bytes ++ ", true, " ++ c3Bytes txt ++ " }"

private def renderPeerMayNameVector (v : PeerMayNameVector) : String :=
  "    { " ++ c3Bytes v.proxyText ++ ", " ++ c3Bytes v.peerText ++ ", " ++ c3Bool v.expected ++ " }"

private def renderCallerAddressVector (v : CallerAddressVector) : String :=
  "    { " ++ c3Bool v.hasRequest ++ ", " ++ c3Bool v.trustProxy ++ ", " ++ c3Bytes v.proxyText ++ ", " ++
    c3Bytes v.peerText ++ ", " ++ c3Bytes v.h1Name ++ ", " ++ c3Bytes v.h1Val ++ ", " ++
    c3Bytes v.h2Name ++ ", " ++ c3Bytes v.h2Val ++ ", " ++
    c3Kind v.expected.kind ++ ", " ++ c3ByteArray16 v.expected.bytes ++ " }"

def generated : List (String × String) :=
  let body :=
    generatedHeader ++
    renderArray "LeanAddressesParseVec" "LEAN_ADDRESSES_IPV4_VECTORS" ipv4ParseVectors renderParseVector ++
    renderArray "LeanAddressesParseVec" "LEAN_ADDRESSES_IPV6_VECTORS" ipv6ParseVectors renderParseVector ++
    renderArray "LeanAddressesParseVec" "LEAN_ADDRESSES_PARSE_ADDR_VECTORS" parseAddressVectors renderParseVector ++
    renderArray "LeanAddressesPublicVec" "LEAN_ADDRESSES_PUBLIC_VECTORS" publicUnicastVectors renderPublicUnicastVector ++
    renderArray "LeanAddressesBucketVec" "LEAN_ADDRESSES_BUCKET_VECTORS" bucketKeyVectors renderBucketKeyVector ++
    renderArray "LeanAddressesProxyParseVec" "LEAN_ADDRESSES_PROXY_PARSE_VECTORS" proxyParseVectors renderProxyParseVector ++
    renderArray "LeanAddressesProxyMatchVec" "LEAN_ADDRESSES_PROXY_MATCH_VECTORS" proxyMatchVectors renderProxyMatchVector ++
    renderArray "LeanAddressesParseVec" "LEAN_ADDRESSES_XFF_VECTORS" xffVectors renderParseVector ++
    renderArray "LeanAddressesRenderVec" "LEAN_ADDRESSES_RENDER_VECTORS" renderKeyVectors renderRenderKeyVector ++
    renderArray "LeanAddressesPeerMayNameVec" "LEAN_ADDRESSES_PEER_MAY_NAME_VECTORS" peerMayNameVectors renderPeerMayNameVector ++
    renderArray "LeanAddressesCallerVec" "LEAN_ADDRESSES_CALLER_VECTORS" callerAddressVectors renderCallerAddressVector ++
    generatedTests
  [("lean_addresses_conformance_test.c3", body)]

end Codegen

end HttpServerSpec.Addresses
