import HttpServerSpec.Emit

namespace HttpServerSpec.ResponseHead

open HttpServerSpec.Emit

/-!
# Formal Model, Specification, Proofs, and Conformance Vectors for `response.c3` Head Building

Covers:
- `get_the_sendable_status`
- `PrebuiltStatusLine` and `get_the_prebuilt_status_line`
- `check_if_the_header_is_writable`, `check_if_the_header_is_framing`
- `stamp_the_security_headers_onto_the_head`
- `build_the_response_head_into_the_buffer`
-/

/-! ## 1. Executable Model -/

def chs (cs : List Char) : List UInt8 :=
  cs.map (fun c => UInt8.ofNat c.toNat)

def isTokenByte (b : UInt8) : Bool :=
  let n := b.toNat
  n == 33 ||
  (35 ≤ n && n ≤ 39) ||
  (42 ≤ n && n ≤ 43) ||
  (45 ≤ n && n ≤ 46) ||
  (48 ≤ n && n ≤ 57) ||
  (65 ≤ n && n ≤ 90) ||
  (94 ≤ n && n ≤ 96) ||
  (97 ≤ n && n ≤ 122) ||
  n == 124 ||
  n == 126

def isTokenBytes (bs : List UInt8) : Bool :=
  !bs.isEmpty && bs.all isTokenByte

def isCntrlByte (b : UInt8) : Bool :=
  b.toNat < 32 || b.toNat == 127

def isWritableHeaderValueByte (b : UInt8) : Bool :=
  b.toNat == 9 || !isCntrlByte b

def isHeaderTextWritable (bs : List UInt8) : Bool :=
  bs.all isWritableHeaderValueByte

def isHeaderWritable (name value : List UInt8) : Bool :=
  isTokenBytes name && isHeaderTextWritable value

def toUpperByte (b : UInt8) : UInt8 :=
  if 97 ≤ b.toNat && b.toNat ≤ 122 then UInt8.ofNat (b.toNat - 32) else b

def eqIgnoreCaseBytes (a b : List UInt8) : Bool :=
  a.map toUpperByte == b.map toUpperByte

def httpVersionPrefixBytes : List UInt8 :=
  chs ['H','T','T','P','/','1','.','1',' ']

def spaceBytes : List UInt8 := [32]
def colonSpaceBytes : List UInt8 := [58, 32]
def crlfBytes : List UInt8 := [13, 10]
def doubleCrlfBytes : List UInt8 := [13, 10, 13, 10]
def spaceCrlfBytes : List UInt8 := [32, 13, 10]

def contentLengthNameBytes : List UInt8 :=
  chs ['c','o','n','t','e','n','t','-','l','e','n','g','t','h']

def contentLengthPrefixBytes : List UInt8 :=
  chs ['c','o','n','t','e','n','t','-','l','e','n','g','t','h',':',' ']

def transferEncodingNameBytes : List UInt8 :=
  chs ['t','r','a','n','s','f','e','r','-','e','n','c','o','d','i','n','g']

def hstsNameBytes : List UInt8 :=
  chs ['s','t','r','i','c','t','-','t','r','a','n','s','p','o','r','t','-','s','e','c','u','r','i','t','y']

def hstsValueBytes : List UInt8 :=
  chs ['m','a','x','-','a','g','e','=','6','3','0','7','2','0','0','0',';',' ','i','n','c','l','u','d','e','S','u','b','D','o','m','a','i','n','s',';',' ','p','r','e','l','o','a','d']

def hstsLineBytes : List UInt8 :=
  chs ['s','t','r','i','c','t','-','t','r','a','n','s','p','o','r','t','-','s','e','c','u','r','i','t','y',':',' ',
       'm','a','x','-','a','g','e','=','6','3','0','7','2','0','0','0',';',' ','i','n','c','l','u','d','e','S','u','b','D','o','m','a','i','n','s',';',' ','p','r','e','l','o','a','d','\r','\n']

def isFramingHeader (name : List UInt8) : Bool :=
  eqIgnoreCaseBytes name contentLengthNameBytes ||
  eqIgnoreCaseBytes name transferEncodingNameBytes

def natToDecimalDigits (n : Nat) : List UInt8 :=
  if h : n < 10 then
    [UInt8.ofNat (48 + n)]
  else
    have : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
    natToDecimalDigits (n / 10) ++ [UInt8.ofNat (48 + n % 10)]
termination_by n

def intToDecimalBytes (i : Int) : List UInt8 :=
  if i < 0 then 45 :: natToDecimalDigits (-i).toNat
  else natToDecimalDigits i.toNat

def getSendableStatus (status : Int) : Int :=
  if status < 100 || status > 599 then 500 else status

inductive PrebuiltStatusLine where
  | ok
  | created
  | accepted
  | noContent
  | partialContent
  | movedPermanently
  | found
  | notModified
  | temporaryRedirect
  | permanentRedirect
  | badRequest
  | unauthorized
  | forbidden
  | notFound
  | methodNotAllowed
  | notAcceptable
  | requestTimeout
  | conflict
  | gone
  | payloadTooLarge
  | unsupportedMediaType
  | unprocessableEntity
  | tooManyRequests
  | requestHeaderFieldsTooLarge
  | internalServerError
  | notImplemented
  | badGateway
  | serviceUnavailable
  | gatewayTimeout
  deriving DecidableEq, Repr

def allPrebuiltStatusLines : List PrebuiltStatusLine :=
  [ .ok, .created, .accepted, .noContent, .partialContent
  , .movedPermanently, .found, .notModified, .temporaryRedirect, .permanentRedirect
  , .badRequest, .unauthorized, .forbidden, .notFound, .methodNotAllowed
  , .notAcceptable, .requestTimeout, .conflict, .gone, .payloadTooLarge
  , .unsupportedMediaType, .unprocessableEntity, .tooManyRequests, .requestHeaderFieldsTooLarge
  , .internalServerError, .notImplemented, .badGateway, .serviceUnavailable, .gatewayTimeout
  ]

def PrebuiltStatusLine.statusCode : PrebuiltStatusLine → Int
  | .ok => 200
  | .created => 201
  | .accepted => 202
  | .noContent => 204
  | .partialContent => 206
  | .movedPermanently => 301
  | .found => 302
  | .notModified => 304
  | .temporaryRedirect => 307
  | .permanentRedirect => 308
  | .badRequest => 400
  | .unauthorized => 401
  | .forbidden => 403
  | .notFound => 404
  | .methodNotAllowed => 405
  | .notAcceptable => 406
  | .requestTimeout => 408
  | .conflict => 409
  | .gone => 410
  | .payloadTooLarge => 413
  | .unsupportedMediaType => 415
  | .unprocessableEntity => 422
  | .tooManyRequests => 429
  | .requestHeaderFieldsTooLarge => 431
  | .internalServerError => 500
  | .notImplemented => 501
  | .badGateway => 502
  | .serviceUnavailable => 503
  | .gatewayTimeout => 504

def PrebuiltStatusLine.reasonBytes : PrebuiltStatusLine → List UInt8
  | .ok => chs ['O','K']
  | .created => chs ['C','r','e','a','t','e','d']
  | .accepted => chs ['A','c','c','e','p','t','e','d']
  | .noContent => chs ['N','o',' ','C','o','n','t','e','n','t']
  | .partialContent => chs ['P','a','r','t','i','a','l',' ','C','o','n','t','e','n','t']
  | .movedPermanently => chs ['M','o','v','e','d',' ','P','e','r','m','a','n','e','n','t','l','y']
  | .found => chs ['F','o','u','n','d']
  | .notModified => chs ['N','o','t',' ','M','o','d','i','f','i','e','d']
  | .temporaryRedirect => chs ['T','e','m','p','o','r','a','r','y',' ','R','e','d','i','r','e','c','t']
  | .permanentRedirect => chs ['P','e','r','m','a','n','e','n','t',' ','R','e','d','i','r','e','c','t']
  | .badRequest => chs ['B','a','d',' ','R','e','q','u','e','s','t']
  | .unauthorized => chs ['U','n','a','u','t','h','o','r','i','z','e','d']
  | .forbidden => chs ['F','o','r','b','i','d','d','e','n']
  | .notFound => chs ['N','o','t',' ','F','o','u','n','d']
  | .methodNotAllowed => chs ['M','e','t','h','o','d',' ','N','o','t',' ','A','l','l','o','w','e','d']
  | .notAcceptable => chs ['N','o','t',' ','A','c','c','e','p','t','a','b','l','e']
  | .requestTimeout => chs ['R','e','q','u','e','s','t',' ','T','i','m','e','o','u','t']
  | .conflict => chs ['C','o','n','f','l','i','c','t']
  | .gone => chs ['G','o','n','e']
  | .payloadTooLarge => chs ['P','a','y','l','o','a','d',' ','T','o','o',' ','L','a','r','g','e']
  | .unsupportedMediaType => chs ['U','n','s','u','p','p','o','r','t','e','d',' ','M','e','d','i','a',' ','T','y','p','e']
  | .unprocessableEntity => chs ['U','n','p','r','o','c','e','s','s','a','b','l','e',' ','E','n','t','i','t','y']
  | .tooManyRequests => chs ['T','o','o',' ','M','a','n','y',' ','R','e','q','u','e','s','t','s']
  | .requestHeaderFieldsTooLarge => chs ['R','e','q','u','e','s','t',' ','H','e','a','d','e','r',' ','F','i','e','l','d','s',' ','T','o','o',' ','L','a','r','g','e']
  | .internalServerError => chs ['I','n','t','e','r','n','a','l',' ','S','e','r','v','e','r',' ','E','r','r','o','r']
  | .notImplemented => chs ['N','o','t',' ','I','m','p','l','e','m','e','n','t','e','d']
  | .badGateway => chs ['B','a','d',' ','G','a','t','e','w','a','y']
  | .serviceUnavailable => chs ['S','e','r','v','i','c','e',' ','U','n','a','v','a','i','l','a','b','l','e']
  | .gatewayTimeout => chs ['G','a','t','e','w','a','y',' ','T','i','m','e','o','u','t']

def PrebuiltStatusLine.statusLineBytes : PrebuiltStatusLine → List UInt8
  | .ok => chs ['H','T','T','P','/','1','.','1',' ','2','0','0',' ','O','K','\r','\n']
  | .created => chs ['H','T','T','P','/','1','.','1',' ','2','0','1',' ','C','r','e','a','t','e','d','\r','\n']
  | .accepted => chs ['H','T','T','P','/','1','.','1',' ','2','0','2',' ','A','c','c','e','p','t','e','d','\r','\n']
  | .noContent => chs ['H','T','T','P','/','1','.','1',' ','2','0','4',' ','N','o',' ','C','o','n','t','e','n','t','\r','\n']
  | .partialContent => chs ['H','T','T','P','/','1','.','1',' ','2','0','6',' ','P','a','r','t','i','a','l',' ','C','o','n','t','e','n','t','\r','\n']
  | .movedPermanently => chs ['H','T','T','P','/','1','.','1',' ','3','0','1',' ','M','o','v','e','d',' ','P','e','r','m','a','n','e','n','t','l','y','\r','\n']
  | .found => chs ['H','T','T','P','/','1','.','1',' ','3','0','2',' ','F','o','u','n','d','\r','\n']
  | .notModified => chs ['H','T','T','P','/','1','.','1',' ','3','0','4',' ','N','o','t',' ','M','o','d','i','f','i','e','d','\r','\n']
  | .temporaryRedirect => chs ['H','T','T','P','/','1','.','1',' ','3','0','7',' ','T','e','m','p','o','r','a','r','y',' ','R','e','d','i','r','e','c','t','\r','\n']
  | .permanentRedirect => chs ['H','T','T','P','/','1','.','1',' ','3','0','8',' ','P','e','r','m','a','n','e','n','t',' ','R','e','d','i','r','e','c','t','\r','\n']
  | .badRequest => chs ['H','T','T','P','/','1','.','1',' ','4','0','0',' ','B','a','d',' ','R','e','q','u','e','s','t','\r','\n']
  | .unauthorized => chs ['H','T','T','P','/','1','.','1',' ','4','0','1',' ','U','n','a','u','t','h','o','r','i','z','e','d','\r','\n']
  | .forbidden => chs ['H','T','T','P','/','1','.','1',' ','4','0','3',' ','F','o','r','b','i','d','d','e','n','\r','\n']
  | .notFound => chs ['H','T','T','P','/','1','.','1',' ','4','0','4',' ','N','o','t',' ','F','o','u','n','d','\r','\n']
  | .methodNotAllowed => chs ['H','T','T','P','/','1','.','1',' ','4','0','5',' ','M','e','t','h','o','d',' ','N','o','t',' ','A','l','l','o','w','e','d','\r','\n']
  | .notAcceptable => chs ['H','T','T','P','/','1','.','1',' ','4','0','6',' ','N','o','t',' ','A','c','c','e','p','t','a','b','l','e','\r','\n']
  | .requestTimeout => chs ['H','T','T','P','/','1','.','1',' ','4','0','8',' ','R','e','q','u','e','s','t',' ','T','i','m','e','o','u','t','\r','\n']
  | .conflict => chs ['H','T','T','P','/','1','.','1',' ','4','0','9',' ','C','o','n','f','l','i','c','t','\r','\n']
  | .gone => chs ['H','T','T','P','/','1','.','1',' ','4','1','0',' ','G','o','n','e','\r','\n']
  | .payloadTooLarge => chs ['H','T','T','P','/','1','.','1',' ','4','1','3',' ','P','a','y','l','o','a','d',' ','T','o','o',' ','L','a','r','g','e','\r','\n']
  | .unsupportedMediaType => chs ['H','T','T','P','/','1','.','1',' ','4','1','5',' ','U','n','s','u','p','p','o','r','t','e','d',' ','M','e','d','i','a',' ','T','y','p','e','\r','\n']
  | .unprocessableEntity => chs ['H','T','T','P','/','1','.','1',' ','4','2','2',' ','U','n','p','r','o','c','e','s','s','a','b','l','e',' ','E','n','t','i','t','y','\r','\n']
  | .tooManyRequests => chs ['H','T','T','P','/','1','.','1',' ','4','2','9',' ','T','o','o',' ','M','a','n','y',' ','R','e','q','u','e','s','t','s','\r','\n']
  | .requestHeaderFieldsTooLarge => chs ['H','T','T','P','/','1','.','1',' ','4','3','1',' ','R','e','q','u','e','s','t',' ','H','e','a','d','e','r',' ','F','i','e','l','d','s',' ','T','o','o',' ','L','a','r','g','e','\r','\n']
  | .internalServerError => chs ['H','T','T','P','/','1','.','1',' ','5','0','0',' ','I','n','t','e','r','n','a','l',' ','S','e','r','v','e','r',' ','E','r','r','o','r','\r','\n']
  | .notImplemented => chs ['H','T','T','P','/','1','.','1',' ','5','0','1',' ','N','o','t',' ','I','m','p','l','e','m','e','n','t','e','d','\r','\n']
  | .badGateway => chs ['H','T','T','P','/','1','.','1',' ','5','0','2',' ','B','a','d',' ','G','a','t','e','w','a','y','\r','\n']
  | .serviceUnavailable => chs ['H','T','T','P','/','1','.','1',' ','5','0','3',' ','S','e','r','v','i','c','e',' ','U','n','a','v','a','i','l','a','b','l','e','\r','\n']
  | .gatewayTimeout => chs ['H','T','T','P','/','1','.','1',' ','5','0','4',' ','G','a','t','e','w','a','y',' ','T','i','m','e','o','u','t','\r','\n']

def findPrebuiltStatusLine (status : Int) : List PrebuiltStatusLine → List UInt8
  | [] => []
  | entry :: rest =>
    if entry.statusCode == status then entry.statusLineBytes
    else findPrebuiltStatusLine status rest

def getPrebuiltStatusLine (status : Int) : List UInt8 :=
  findPrebuiltStatusLine status allPrebuiltStatusLines

structure HeaderPair where
  name : List UInt8
  value : List UInt8
  deriving DecidableEq, Repr

inductive SecurityHeader where
  | permissionsPolicy
  | referrerPolicy
  | contentSecurityPolicy
  | xFrameOptions
  | xContentTypeOptions
  deriving DecidableEq, Repr

def allSecurityHeaders : List SecurityHeader :=
  [ .permissionsPolicy
  , .referrerPolicy
  , .contentSecurityPolicy
  , .xFrameOptions
  , .xContentTypeOptions
  ]

def SecurityHeader.nameBytes : SecurityHeader → List UInt8
  | .permissionsPolicy => chs ['p','e','r','m','i','s','s','i','o','n','s','-','p','o','l','i','c','y']
  | .referrerPolicy => chs ['r','e','f','e','r','r','e','r','-','p','o','l','i','c','y']
  | .contentSecurityPolicy => chs ['c','o','n','t','e','n','t','-','s','e','c','u','r','i','t','y','-','p','o','l','i','c','y']
  | .xFrameOptions => chs ['x','-','f','r','a','m','e','-','o','p','t','i','o','n','s']
  | .xContentTypeOptions => chs ['x','-','c','o','n','t','e','n','t','-','t','y','p','e','-','o','p','t','i','o','n','s']

def SecurityHeader.valueBytes : SecurityHeader → List UInt8
  | .permissionsPolicy => chs ['g','e','o','l','o','c','a','t','i','o','n','=','(',')',',',' ','m','i','c','r','o','p','h','o','n','e','=','(',')',',',' ','c','a','m','e','r','a','=','(',')']
  | .referrerPolicy => chs ['s','t','r','i','c','t','-','o','r','i','g','i','n','-','w','h','e','n','-','c','r','o','s','s','-','o','r','i','g','i','n']
  | .contentSecurityPolicy => chs ['d','e','f','a','u','l','t','-','s','r','c',' ','\'','n','o','n','e','\'',';',' ','f','r','a','m','e','-','a','n','c','e','s','t','o','r','s',' ','\'','n','o','n','e','\'',';',' ','b','a','s','e','-','u','r','i',' ','\'','n','o','n','e','\'']
  | .xFrameOptions => chs ['D','E','N','Y']
  | .xContentTypeOptions => chs ['n','o','s','n','i','f','f']

def SecurityHeader.lineBytes : SecurityHeader → List UInt8
  | .permissionsPolicy => chs ['p','e','r','m','i','s','s','i','o','n','s','-','p','o','l','i','c','y',':',' ','g','e','o','l','o','c','a','t','i','o','n','=','(',')',',',' ','m','i','c','r','o','p','h','o','n','e','=','(',')',',',' ','c','a','m','e','r','a','=','(',')','\r','\n']
  | .referrerPolicy => chs ['r','e','f','e','r','r','e','r','-','p','o','l','i','c','y',':',' ','s','t','r','i','c','t','-','o','r','i','g','i','n','-','w','h','e','n','-','c','r','o','s','s','-','o','r','i','g','i','n','\r','\n']
  | .contentSecurityPolicy => chs ['c','o','n','t','e','n','t','-','s','e','c','u','r','i','t','y','-','p','o','l','i','c','y',':',' ','d','e','f','a','u','l','t','-','s','r','c',' ','\'','n','o','n','e','\'',';',' ','f','r','a','m','e','-','a','n','c','e','s','t','o','r','s',' ','\'','n','o','n','e','\'',';',' ','b','a','s','e','-','u','r','i',' ','\'','n','o','n','e','\'','\r','\n']
  | .xFrameOptions => chs ['x','-','f','r','a','m','e','-','o','p','t','i','o','n','s',':',' ','D','E','N','Y','\r','\n']
  | .xContentTypeOptions => chs ['x','-','c','o','n','t','e','n','t','-','t','y','p','e','-','o','p','t','i','o','n','s',':',' ','n','o','s','n','i','f','f','\r','\n']

def findResponseHeaderIndexAux : List HeaderPair → List UInt8 → Nat → Int
  | [], _, _ => -1
  | pair :: rest, targetName, idx =>
    if eqIgnoreCaseBytes pair.name targetName && isHeaderWritable pair.name pair.value then (idx : Int)
    else findResponseHeaderIndexAux rest targetName (idx + 1)

def findResponseHeaderIndex (headers : List HeaderPair) (targetName : List UInt8) : Int :=
  findResponseHeaderIndexAux headers targetName 0

def stampSecurityHeaderList (headers : List HeaderPair) : List SecurityHeader → List UInt8
  | [] => []
  | sec :: rest =>
    let prefixBytes :=
      if findResponseHeaderIndex headers sec.nameBytes ≥ 0 then []
      else sec.lineBytes
    prefixBytes ++ stampSecurityHeaderList headers rest

def stampSecurityHeaders (headers : List HeaderPair) (isDevelopment : Bool) : List UInt8 :=
  let hstsBytes :=
    if !isDevelopment && findResponseHeaderIndex headers hstsNameBytes < 0 then hstsLineBytes
    else []
  hstsBytes ++ stampSecurityHeaderList headers allSecurityHeaders

def emitStatusLine (rawStatus : Int) : List UInt8 :=
  if !(getPrebuiltStatusLine (getSendableStatus rawStatus)).isEmpty then
    getPrebuiltStatusLine (getSendableStatus rawStatus)
  else
    httpVersionPrefixBytes ++ intToDecimalBytes (getSendableStatus rawStatus) ++ spaceCrlfBytes

def emitHandlerHeaders : List HeaderPair → List UInt8
  | [] => []
  | pair :: rest =>
    let line :=
      if !isHeaderWritable pair.name pair.value then []
      else if isFramingHeader pair.name then []
      else pair.name ++ colonSpaceBytes ++ pair.value ++ crlfBytes
    line ++ emitHandlerHeaders rest

def buildResponseHead
    (rawStatus : Int)
    (headers : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool) : List UInt8 :=
  emitStatusLine rawStatus ++
  emitHandlerHeaders headers ++
  stampSecurityHeaders headers isDevelopment ++
  contentLengthPrefixBytes ++ natToDecimalDigits bodyByteCount ++ doubleCrlfBytes

def responseMaximumHeaderCount : Nat := 64

def responseRefusalHeadBytes : List UInt8 :=
  chs ['H','T','T','P','/','1','.','1',' ','5','0','0',' ','I','n','t','e','r','n','a','l',' ','S','e','r','v','e','r',' ','E','r','r','o','r','\r','\n','c','o','n','t','e','n','t','-','l','e','n','g','t','h',':',' ','0','\r','\n','\r','\n']

structure ResponseState where
  status : Int := 200
  headers : List HeaderPair := []
  hasUnwritableHeader : Bool := false
  body : List UInt8 := []
  deriving DecidableEq, Repr

def writeHeaderToResponse (st : ResponseState) (name value : List UInt8) : ResponseState :=
  if !isHeaderWritable name value then
    { st with hasUnwritableHeader := true }
  else if st.headers.length ≥ responseMaximumHeaderCount then
    st
  else
    { st with headers := st.headers ++ [{ name := name, value := value }] }

def writeHeadersToResponse (st : ResponseState) : List HeaderPair → ResponseState
  | [] => st
  | h :: rest => writeHeadersToResponse (writeHeaderToResponse st h.name h.value) rest

def sendResponseHeadAndBody (st : ResponseState) (isDevelopment : Bool) : List UInt8 × List UInt8 :=
  if st.hasUnwritableHeader then
    (responseRefusalHeadBytes, [])
  else
    (buildResponseHead st.status st.headers st.body.length isDevelopment, st.body)

/-! ## 2. Declarative Specification (Independent of Model Loops) -/

def SendableStatusSpec (raw out : Int) : Prop :=
  (100 ≤ out ∧ out ≤ 599) ∧
  ((100 ≤ raw ∧ raw ≤ 599) → out = raw) ∧
  ((raw < 100 ∨ raw > 599) → out = 500)

def IsThreeDigitCode (bytes : List UInt8) (n : Nat) : Prop :=
  100 ≤ n ∧ n ≤ 599 ∧
  bytes = [
    UInt8.ofNat (48 + n / 100),
    UInt8.ofNat (48 + (n / 10) % 10),
    UInt8.ofNat (48 + n % 10)
  ]

def IsDecimalNatBytes (bytes : List UInt8) (n : Nat) : Prop :=
  bytes ≠ [] ∧
  (∀ b ∈ bytes, 48 ≤ b.toNat ∧ b.toNat ≤ 57) ∧
  (n > 0 → bytes.head? ≠ some 48) ∧
  bytes.foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0 = n

def PrebuiltStatusLineSpec (status : Int) (line : List UInt8) : Prop :=
  ((∃ p : PrebuiltStatusLine, p.statusCode = status) →
    ∃ p : PrebuiltStatusLine,
      p.statusCode = status ∧
      ∃ d0 d1 d2 reason,
        IsThreeDigitCode [d0, d1, d2] status.toNat ∧
        reason ≠ [] ∧
        isHeaderTextWritable reason = true ∧
        line = httpVersionPrefixBytes ++ [d0, d1, d2] ++ spaceBytes ++ reason ++ crlfBytes) ∧
  ((∀ p : PrebuiltStatusLine, p.statusCode ≠ status) → line = [])

def joinCrlfLines (lines : List (List UInt8)) : List UInt8 :=
  (lines.map (fun l => l ++ [13, 10])).flatten ++ [13, 10]

def serializeHeaderPair (h : HeaderPair) : List UInt8 :=
  h.name ++ colonSpaceBytes ++ h.value

def DecomposesAsValidHead
    (bs : List UInt8)
    (statusLineContent : List UInt8)
    (emittedHeaders : List HeaderPair) : Prop :=
  bs = joinCrlfLines (statusLineContent :: emittedHeaders.map serializeHeaderPair) ∧
  isHeaderTextWritable statusLineContent = true ∧
  (∀ h ∈ emittedHeaders, isTokenBytes h.name = true ∧ isHeaderTextWritable h.value = true)

def headerCountByName (headers : List HeaderPair) (targetName : List UInt8) : Nat :=
  (headers.filter (fun h => eqIgnoreCaseBytes h.name targetName)).length

def hasHeaderCaseInsensitive (headers : List HeaderPair) (targetName : List UInt8) : Prop :=
  ∃ h ∈ headers, eqIgnoreCaseBytes h.name targetName = true

def allHeadersWritable (headers : List HeaderPair) : Prop :=
  ∀ h ∈ headers, isHeaderWritable h.name h.value = true

def ResponseHeadSpec
    (rawStatus : Int)
    (inputHeaders : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool)
    (bs : List UInt8) : Prop :=
  ∃ statusLineContent outStatus emittedHeaders,
    DecomposesAsValidHead bs statusLineContent emittedHeaders ∧
    SendableStatusSpec rawStatus outStatus ∧
    (∃ d0 d1 d2 reason,
      IsThreeDigitCode [d0, d1, d2] outStatus.toNat ∧
      isHeaderTextWritable reason = true ∧
      statusLineContent = httpVersionPrefixBytes ++ [d0, d1, d2] ++ spaceBytes ++ reason) ∧
    headerCountByName emittedHeaders transferEncodingNameBytes = 0 ∧
    headerCountByName emittedHeaders contentLengthNameBytes = 1 ∧
    (∃ clVal,
      emittedHeaders.getLast? = some { name := contentLengthNameBytes, value := clVal } ∧
      IsDecimalNatBytes clVal bodyByteCount) ∧
    (let keptHandler := inputHeaders.filter (fun h => isHeaderWritable h.name h.value && !isFramingHeader h.name)
     emittedHeaders.take keptHandler.length = keptHandler) ∧
    (∀ sec : SecurityHeader,
      hasHeaderCaseInsensitive emittedHeaders sec.nameBytes ∧
      ((∀ h ∈ inputHeaders, eqIgnoreCaseBytes h.name sec.nameBytes = false) →
        { name := sec.nameBytes, value := sec.valueBytes } ∈ emittedHeaders)) ∧
    ((!isDevelopment →
      hasHeaderCaseInsensitive emittedHeaders hstsNameBytes ∧
      ((∀ h ∈ inputHeaders, eqIgnoreCaseBytes h.name hstsNameBytes = false) →
        { name := hstsNameBytes, value := hstsValueBytes } ∈ emittedHeaders)) ∧
     (isDevelopment →
      (∀ h ∈ inputHeaders, eqIgnoreCaseBytes h.name hstsNameBytes = false) →
      headerCountByName emittedHeaders hstsNameBytes = 0))

/-! ## 3. Helper Lemmas & Theorems -/

private theorem uint8_ofNat_toNat_lt {n : Nat} (hn : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.toNat, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem foldl_digit_append (acc d : Nat) (bs : List UInt8) :
    (bs ++ [UInt8.ofNat (48 + d)]).foldl (fun a b => a * 10 + (b.toNat - 48)) acc =
    (bs.foldl (fun a b => a * 10 + (b.toNat - 48)) acc) * 10 + ((UInt8.ofNat (48 + d)).toNat - 48) := by
  simp [List.foldl_append]

private theorem natToDecimalDigits_nonempty (n : Nat) : natToDecimalDigits n ≠ [] := by
  rw [natToDecimalDigits]
  split
  · simp
  · simp

private theorem natToDecimalDigits_all_digits (n : Nat) :
    ∀ b ∈ natToDecimalDigits n, 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToDecimalDigits]
    split
    · next hlt =>
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      have hbd : 48 + n < 256 := by omega
      rw [uint8_ofNat_toNat_lt hbd]
      omega
    · next hge =>
      intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb1 | hb2
      · have hdiv : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
        exact ih (n / 10) hdiv b hb1
      · subst hb2
        have hrem : n % 10 < 10 := Nat.mod_lt n (by decide)
        have hbd : 48 + n % 10 < 256 := by omega
        rw [uint8_ofNat_toNat_lt hbd]
        omega

private theorem natToDecimalDigits_head_ne_zero {n : Nat} (hn : n > 0) :
    (natToDecimalDigits n).head? ≠ some 48 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToDecimalDigits]
    split
    · next hlt =>
      simp only [List.head?_cons]
      intro heq
      injection heq with heq0
      have h1 : (UInt8.ofNat (48 + n)).toNat = (48 : UInt8).toNat := congrArg UInt8.toNat heq0
      have hbd : 48 + n < 256 := by omega
      rw [uint8_ofNat_toNat_lt hbd] at h1
      have h48 : (48 : UInt8).toNat = 48 := by decide
      omega
    · next hge =>
      have hne : natToDecimalDigits (n / 10) ≠ [] := natToDecimalDigits_nonempty (n / 10)
      have hprev := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      cases hhd : natToDecimalDigits (n / 10) with
      | nil => exact absurd hhd hne
      | cons d ds =>
        rw [hhd] at hprev
        simpa using hprev

private theorem natToDecimalDigits_foldl (n : Nat) :
    (natToDecimalDigits n).foldl (fun acc b => acc * 10 + (b.toNat - 48)) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToDecimalDigits]
    split
    · next hlt =>
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
      have hbd : 48 + n < 256 := by omega
      rw [uint8_ofNat_toNat_lt hbd]
      omega
    · next hge =>
      rw [foldl_digit_append]
      have hdiv_lt : n / 10 < n := Nat.div_lt_self (by omega) (by decide)
      rw [ih (n / 10) hdiv_lt]
      have hrem : n % 10 < 10 := Nat.mod_lt n (by decide)
      have hbd : 48 + n % 10 < 256 := by omega
      rw [uint8_ofNat_toNat_lt hbd]
      omega

theorem natToDecimalDigits_meets_spec (n : Nat) : IsDecimalNatBytes (natToDecimalDigits n) n :=
  ⟨natToDecimalDigits_nonempty n,
   natToDecimalDigits_all_digits n,
   natToDecimalDigits_head_ne_zero,
   natToDecimalDigits_foldl n⟩

theorem isDecimalNatBytes_injective_value {bs : List UInt8} {n1 n2 : Nat}
    (h1 : IsDecimalNatBytes bs n1) (h2 : IsDecimalNatBytes bs n2) : n1 = n2 := by
  have hf1 := h1.2.2.2
  have hf2 := h2.2.2.2
  omega

theorem natToDecimalDigits_three_digits {n : Nat} (hlo : 100 ≤ n) (hhi : n ≤ 599) :
    IsThreeDigitCode (natToDecimalDigits n) n := by
  refine ⟨hlo, hhi, ?_⟩
  have hge1 : ¬ n < 10 := by omega
  have hge2 : ¬ n / 10 < 10 := by omega
  have hlt3 : n / 10 / 10 < 10 := by omega
  rw [natToDecimalDigits]
  simp only [hge1, ↓reduceDIte]
  rw [natToDecimalDigits]
  simp only [hge2, ↓reduceDIte]
  rw [natToDecimalDigits]
  simp only [hlt3, ↓reduceDIte]
  have h1 : n / 10 / 10 = n / 100 := by omega
  simp [h1]

theorem natToDecimalDigits_bounded_len_int64 {n : Nat} (hn : n ≤ 9223372036854775807) :
    (natToDecimalDigits n).length ≤ 19 := by
  have hlen : ∀ k m : Nat, m < 10 ^ (k + 1) → (natToDecimalDigits m).length ≤ k + 1 := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm10 : m < 10 := by simpa using hm
      rw [natToDecimalDigits]
      simp [hm10]
    | succ k ih =>
      intro m hm
      by_cases hm10 : m < 10
      · rw [natToDecimalDigits]
        simp [hm10]
      · rw [natToDecimalDigits]
        simp only [hm10, ↓reduceDIte, List.length_append, List.length_cons, List.length_nil]
        have hpow : m / 10 < 10 ^ (k + 1) := by
          have : 10 ^ (k + 1 + 1) = 10 ^ (k + 1) * 10 := Nat.pow_succ 10 (k + 1)
          omega
        have := ih (m / 10) hpow
        omega
  have h19 : n < 10 ^ 19 := by omega
  exact hlen 18 n h19

/-! ### Theorems for `getSendableStatus` (5 theorems) -/

theorem getSendableStatus_in_range (s : Int) :
    100 ≤ getSendableStatus s ∧ getSendableStatus s ≤ 599 := by
  unfold getSendableStatus
  by_cases h1 : s < 100 <;> by_cases h2 : s > 599 <;> simp [h1, h2] <;> omega

theorem getSendableStatus_idempotent (s : Int) :
    getSendableStatus (getSendableStatus s) = getSendableStatus s := by
  unfold getSendableStatus
  by_cases h1 : s < 100 <;> by_cases h2 : s > 599 <;> simp [h1, h2]
  all_goals omega

theorem getSendableStatus_meets_spec (s : Int) :
    SendableStatusSpec s (getSendableStatus s) := by
  unfold SendableStatusSpec getSendableStatus
  by_cases h1 : s < 100
  · simp [h1]; omega
  · by_cases h2 : s > 599
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem getSendableStatus_int32_range (s : Int) :
    -2147483648 ≤ getSendableStatus s ∧ getSendableStatus s ≤ 2147483647 := by
  have ⟨hlo, hhi⟩ := getSendableStatus_in_range s
  omega

theorem getSendableStatus_clamps_attack_values (s : Int) (h : s < 100 ∨ s > 599) :
    getSendableStatus s = 500 := by
  unfold getSendableStatus
  rcases h with hlt | hgt
  · simp [hlt]
  · by_cases h1 : s < 100 <;> simp [h1, hgt]

/-! ### Theorems for `PrebuiltStatusLine` and `getPrebuiltStatusLine` (6 theorems) -/

theorem prebuiltStatusLine_code_in_range (p : PrebuiltStatusLine) :
    100 ≤ p.statusCode ∧ p.statusCode ≤ 599 := by
  cases p <;> decide

theorem prebuiltStatusLine_injective_code (p1 p2 : PrebuiltStatusLine)
    (h : p1.statusCode = p2.statusCode) : p1 = p2 := by
  cases p1 <;> cases p2 <;> simp_all [PrebuiltStatusLine.statusCode]

theorem prebuiltStatusLine_matches_entry (p : PrebuiltStatusLine) :
    getPrebuiltStatusLine p.statusCode = p.statusLineBytes := by
  cases p <;> decide

theorem prebuiltStatusLine_format_matches_code_and_reason (p : PrebuiltStatusLine) :
    p.statusLineBytes =
      httpVersionPrefixBytes ++
      natToDecimalDigits p.statusCode.toNat ++
      spaceBytes ++
      p.reasonBytes ++
      crlfBytes ∧
    p.reasonBytes ≠ [] ∧
    isHeaderTextWritable p.reasonBytes = true := by
  have hcode := prebuiltStatusLine_code_in_range p
  have htoNat : 100 ≤ p.statusCode.toNat ∧ p.statusCode.toNat ≤ 599 := by omega
  have hdigits := (natToDecimalDigits_three_digits htoNat.1 htoNat.2).2.2
  rw [hdigits]
  cases p
  all_goals decide

theorem getPrebuiltStatusLine_meets_spec (s : Int) :
    PrebuiltStatusLineSpec s (getPrebuiltStatusLine s) := by
  unfold PrebuiltStatusLineSpec
  constructor
  · intro ⟨p, hp⟩
    subst hp
    refine ⟨p, rfl, ?_⟩
    have ⟨hlo, hhi⟩ := prebuiltStatusLine_code_in_range p
    have htoNat : 100 ≤ p.statusCode.toNat ∧ p.statusCode.toNat ≤ 599 := by omega
    have h3 := natToDecimalDigits_three_digits htoNat.1 htoNat.2
    rcases h3 with ⟨_, _, hdigits⟩
    have hfmt := prebuiltStatusLine_format_matches_code_and_reason p
    refine ⟨UInt8.ofNat (48 + p.statusCode.toNat / 100),
            UInt8.ofNat (48 + (p.statusCode.toNat / 10) % 10),
            UInt8.ofNat (48 + p.statusCode.toNat % 10),
            p.reasonBytes,
            ⟨htoNat.1, htoNat.2, rfl⟩,
            hfmt.2.1, hfmt.2.2, ?_⟩
    rw [prebuiltStatusLine_matches_entry p, hfmt.1, hdigits]
  · intro hnot
    have hloop : ∀ entries : List PrebuiltStatusLine,
        (∀ p ∈ entries, p.statusCode ≠ s) → findPrebuiltStatusLine s entries = [] := by
      intro entries hent
      induction entries with
      | nil => rfl
      | cons e rest ih =>
        unfold findPrebuiltStatusLine
        have hne : (e.statusCode == s) = false := by
          simp only [beq_eq_false_iff_ne]
          exact hent e (List.mem_cons_self ..)
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (fun p hp => hent p (List.mem_cons_of_mem _ hp))
    exact hloop allPrebuiltStatusLines (fun p _ => hnot p)

theorem getPrebuiltStatusLine_injective_nonempty {s1 s2 : Int}
    (hne : getPrebuiltStatusLine s1 ≠ [])
    (heq : getPrebuiltStatusLine s1 = getPrebuiltStatusLine s2) : s1 = s2 := by
  have h1 := getPrebuiltStatusLine_meets_spec s1
  have h2 := getPrebuiltStatusLine_meets_spec s2
  by_cases hex1 : ∃ p : PrebuiltStatusLine, p.statusCode = s1
  · by_cases hex2 : ∃ p : PrebuiltStatusLine, p.statusCode = s2
    · rcases hex1 with ⟨p1, rfl⟩
      rcases hex2 with ⟨p2, rfl⟩
      rw [prebuiltStatusLine_matches_entry p1, prebuiltStatusLine_matches_entry p2] at heq
      have hinjCheck : (allPrebuiltStatusLines.all fun a =>
          allPrebuiltStatusLines.all fun b =>
            !(a.statusLineBytes == b.statusLineBytes) || (a == b)) = true := by decide
      have ha : p1 ∈ allPrebuiltStatusLines := by cases p1 <;> decide
      have hb : p2 ∈ allPrebuiltStatusLines := by cases p2 <;> decide
      have hchk := (List.all_eq_true.mp ((List.all_eq_true.mp hinjCheck) p1 ha)) p2 hb
      have heqb : (p1.statusLineBytes == p2.statusLineBytes) = true := beq_iff_eq.mpr heq
      simp only [heqb, Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
      subst hchk
      rfl
    · have hnot2 : ∀ p : PrebuiltStatusLine, p.statusCode ≠ s2 := fun p hp => hex2 ⟨p, hp⟩
      rw [h2.2 hnot2] at heq
      exact absurd heq hne
  · have hnot1 : ∀ p : PrebuiltStatusLine, p.statusCode ≠ s1 := fun p hp => hex1 ⟨p, hp⟩
    exact absurd (h1.2 hnot1) hne

/-! ### Theorems for Header Writability & Framing Classification (5 theorems) -/

theorem isTokenByte_excludes_delimiters (b : UInt8)
    (h : b = 0 ∨ b = 9 ∨ b = 10 ∨ b = 13 ∨ b = 32 ∨ b = 58 ∨ b = 127 ∨ b.toNat ≥ 128) :
    isTokenByte b = false := by
  unfold isTokenByte
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hhi <;> try decide
  simp; omega

theorem isTokenBytes_rejects_empty_and_delimiters (bs : List UInt8)
    (h : bs = [] ∨ 0 ∈ bs ∨ 10 ∈ bs ∨ 13 ∈ bs ∨ 32 ∈ bs ∨ 58 ∈ bs) :
    isTokenBytes bs = false := by
  unfold isTokenBytes
  rcases h with rfl | h0 | h10 | h13 | h32 | h58
  · simp
  · by_cases hempty : bs.isEmpty
    · simp [hempty]
    · simp
      intro _; exact ⟨0, h0, by decide⟩
  · by_cases hempty : bs.isEmpty
    · simp [hempty]
    · simp
      intro _; exact ⟨10, h10, by decide⟩
  · by_cases hempty : bs.isEmpty
    · simp [hempty]
    · simp
      intro _; exact ⟨13, h13, by decide⟩
  · by_cases hempty : bs.isEmpty
    · simp [hempty]
    · simp
      intro _; exact ⟨32, h32, by decide⟩
  · by_cases hempty : bs.isEmpty
    · simp [hempty]
    · simp
      intro _; exact ⟨58, h58, by decide⟩

theorem isHeaderTextWritable_rejects_crlf_nul_del (bs : List UInt8)
    (h : 0 ∈ bs ∨ 10 ∈ bs ∨ 13 ∈ bs ∨ 127 ∈ bs) :
    isHeaderTextWritable bs = false := by
  unfold isHeaderTextWritable
  simp
  rcases h with h0 | h10 | h13 | h127
  · exact ⟨0, h0, by decide⟩
  · exact ⟨10, h10, by decide⟩
  · exact ⟨13, h13, by decide⟩
  · exact ⟨127, h127, by decide⟩

theorem isHeaderWritable_rejects_crlf_in_name_or_value (name value : List UInt8)
    (h : 13 ∈ name ∨ 10 ∈ name ∨ 58 ∈ name ∨ 13 ∈ value ∨ 10 ∈ value ∨ 0 ∈ value) :
    isHeaderWritable name value = false := by
  unfold isHeaderWritable
  rcases h with h1 | h2 | h3 | h4 | h5 | h6
  · simp [isTokenBytes_rejects_empty_and_delimiters name (Or.inr (Or.inr (Or.inr (Or.inl h1))))]
  · simp [isTokenBytes_rejects_empty_and_delimiters name (Or.inr (Or.inr (Or.inl h2)))]
  · simp [isTokenBytes_rejects_empty_and_delimiters name (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3)))))]
  · simp [isHeaderTextWritable_rejects_crlf_nul_del value (Or.inr (Or.inr (Or.inl h4)))]
  · simp [isHeaderTextWritable_rejects_crlf_nul_del value (Or.inr (Or.inl h5))]
  · simp [isHeaderTextWritable_rejects_crlf_nul_del value (Or.inl h6)]

theorem isHeaderTextWritable_allows_tab_and_vchar (bs : List UInt8)
    (h : ∀ b ∈ bs, b.toNat = 9 ∨ (32 ≤ b.toNat ∧ b.toNat ≤ 126)) :
    isHeaderTextWritable bs = true := by
  unfold isHeaderTextWritable
  rw [List.all_eq_true]
  intro b hb
  unfold isWritableHeaderValueByte isCntrlByte
  rcases h b hb with htab | hprint
  · simp [htab]
  · simp; omega

theorem eqIgnoreCaseBytes_refl (a : List UInt8) : eqIgnoreCaseBytes a a = true := by
  simp [eqIgnoreCaseBytes]

theorem eqIgnoreCaseBytes_symm {a b : List UInt8} :
    eqIgnoreCaseBytes a b = eqIgnoreCaseBytes b a := by
  unfold eqIgnoreCaseBytes
  by_cases h : a.map toUpperByte = b.map toUpperByte
  · simp [h]
  · have h' : b.map toUpperByte ≠ a.map toUpperByte := fun heq => h heq.symm
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']

theorem eqIgnoreCaseBytes_trans {a b c : List UInt8}
    (hab : eqIgnoreCaseBytes a b = true) (hbc : eqIgnoreCaseBytes b c = true) :
    eqIgnoreCaseBytes a c = true := by
  simp only [eqIgnoreCaseBytes, beq_iff_eq] at hab hbc ⊢
  exact hab.trans hbc

theorem isFramingHeader_case_insensitive_equiv (name : List UInt8) :
    isFramingHeader name = true ↔
      (eqIgnoreCaseBytes name contentLengthNameBytes = true ∨
       eqIgnoreCaseBytes name transferEncodingNameBytes = true) := by
  unfold isFramingHeader
  simp

/-! ### Theorems for `findResponseHeaderIndex` & `stampSecurityHeaders` (4 theorems) -/

private theorem findResponseHeaderIndexAux_ge_zero_iff (headers : List HeaderPair) (target : List UInt8) (k : Nat) :
    findResponseHeaderIndexAux headers target k ≥ 0 ↔
      ∃ h ∈ headers, eqIgnoreCaseBytes h.name target = true ∧ isHeaderWritable h.name h.value = true := by
  induction headers generalizing k with
  | nil =>
    simp [findResponseHeaderIndexAux]
  | cons hd tl ih =>
    unfold findResponseHeaderIndexAux
    by_cases heq : (eqIgnoreCaseBytes hd.name target && isHeaderWritable hd.name hd.value) = true
    · simp only [heq, ↓reduceIte]
      simp only [Bool.and_eq_true] at heq
      constructor
      · intro _; exact ⟨hd, List.mem_cons_self .., heq⟩
      · intro _; omega
    · have hfalse : (eqIgnoreCaseBytes hd.name target && isHeaderWritable hd.name hd.value) = false :=
        Bool.eq_false_iff.mpr heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [ih (k + 1)]
      constructor
      · intro ⟨h, hh, hmatch⟩
        exact ⟨h, List.mem_cons_of_mem _ hh, hmatch⟩
      · intro ⟨h, hh, hmatch⟩
        rcases List.mem_cons.mp hh with rfl | htl
        · simp [hmatch] at heq
        · exact ⟨h, htl, hmatch⟩

theorem findResponseHeaderIndex_nonneg_iff (headers : List HeaderPair) (target : List UInt8) :
    findResponseHeaderIndex headers target ≥ 0 ↔
      ∃ h ∈ headers, eqIgnoreCaseBytes h.name target = true ∧ isHeaderWritable h.name h.value = true :=
  findResponseHeaderIndexAux_ge_zero_iff headers target 0

theorem findResponseHeaderIndex_neg_iff (headers : List HeaderPair) (target : List UInt8) :
    findResponseHeaderIndex headers target < 0 ↔
      ∀ h ∈ headers, eqIgnoreCaseBytes h.name target = false ∨ isHeaderWritable h.name h.value = false := by
  have hiff := findResponseHeaderIndex_nonneg_iff headers target
  constructor
  · intro hlt h hh
    by_cases hm : eqIgnoreCaseBytes h.name target = true
    · by_cases hw : isHeaderWritable h.name h.value = true
      · have hge := hiff.mpr ⟨h, hh, hm, hw⟩
        omega
      · exact Or.inr (Bool.eq_false_iff.mpr hw)
    · exact Or.inl (Bool.eq_false_iff.mpr hm)
  · intro hall
    by_cases hge : findResponseHeaderIndex headers target ≥ 0
    · rcases hiff.mp hge with ⟨h, hh, hm, hw⟩
      rcases hall h hh with hf | hwf
      · rw [hf] at hm; cases hm
      · rw [hwf] at hw; cases hw
    · omega

/-! ### Structural Header List Model and Equivalence to Byte Serialization -/

def buildSecurityHeaderPairs (headers : List HeaderPair) (isDevelopment : Bool) : List HeaderPair :=
  let hstsPair : List HeaderPair :=
    if !isDevelopment && findResponseHeaderIndex headers hstsNameBytes < 0 then
      [{ name := hstsNameBytes, value := hstsValueBytes }]
    else []
  let secPairs := allSecurityHeaders.foldr
    (fun sec acc =>
      if findResponseHeaderIndex headers sec.nameBytes ≥ 0 then acc
      else { name := sec.nameBytes, value := sec.valueBytes } :: acc)
    []
  hstsPair ++ secPairs

def buildHandlerHeaderPairs (headers : List HeaderPair) : List HeaderPair :=
  headers.filter (fun h => isHeaderWritable h.name h.value && !isFramingHeader h.name)

def buildEmittedHeaderPairs
    (headers : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool) : List HeaderPair :=
  buildHandlerHeaderPairs headers ++
  buildSecurityHeaderPairs headers isDevelopment ++
  [{ name := contentLengthNameBytes, value := natToDecimalDigits bodyByteCount }]

def buildStatusLineContent (rawStatus : Int) : List UInt8 :=
  if !(getPrebuiltStatusLine (getSendableStatus rawStatus)).isEmpty then
    (getPrebuiltStatusLine (getSendableStatus rawStatus)).take
      ((getPrebuiltStatusLine (getSendableStatus rawStatus)).length - 2)
  else
    httpVersionPrefixBytes ++ intToDecimalBytes (getSendableStatus rawStatus) ++ spaceBytes

private theorem prebuiltStatusLine_ends_with_crlf (p : PrebuiltStatusLine) :
    p.statusLineBytes.take (p.statusLineBytes.length - 2) ++ [13, 10] = p.statusLineBytes ∧
    isHeaderTextWritable (p.statusLineBytes.take (p.statusLineBytes.length - 2)) = true ∧
    p.statusLineBytes ≠ [] := by
  cases p <;> decide

private theorem statusLineContent_valid_and_crlf (rawStatus : Int) :
    buildStatusLineContent rawStatus ++ [13, 10] = emitStatusLine rawStatus ∧
    isHeaderTextWritable (buildStatusLineContent rawStatus) = true ∧
    ∃ d0 d1 d2 reason,
      IsThreeDigitCode [d0, d1, d2] (getSendableStatus rawStatus).toNat ∧
      isHeaderTextWritable reason = true ∧
      buildStatusLineContent rawStatus = httpVersionPrefixBytes ++ [d0, d1, d2] ++ spaceBytes ++ reason := by
  unfold buildStatusLineContent emitStatusLine
  have ⟨hlo, hhi⟩ := getSendableStatus_in_range rawStatus
  generalize hs : getSendableStatus rawStatus = s at hlo hhi ⊢
  by_cases hex : ∃ p : PrebuiltStatusLine, p.statusCode = s
  · rcases hex with ⟨p, hp⟩
    rw [← hp, prebuiltStatusLine_matches_entry p]
    have hnotEmpty : (!p.statusLineBytes.isEmpty) = true := by cases p <;> decide
    simp only [hnotEmpty, ↓reduceIte]
    have ⟨hcrlf, hwr, _⟩ := prebuiltStatusLine_ends_with_crlf p
    have hfmt := prebuiltStatusLine_format_matches_code_and_reason p
    have htoNat : 100 ≤ p.statusCode.toNat ∧ p.statusCode.toNat ≤ 599 := by
      have ⟨a, b⟩ := prebuiltStatusLine_code_in_range p
      omega
    have h3 := natToDecimalDigits_three_digits htoNat.1 htoNat.2
    rcases h3 with ⟨_, _, hdigits⟩
    have hcrlfBytes : crlfBytes = [13, 10] := rfl
    have htake : (httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++ spaceBytes ++
        p.reasonBytes ++ [13, 10]).take
        ((httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++ spaceBytes ++
        p.reasonBytes ++ [13, 10]).length - 2) =
        httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++ spaceBytes ++ p.reasonBytes := by
      have hlen : (httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++ spaceBytes ++
          p.reasonBytes ++ [13, 10]).length - 2 =
          (httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++ spaceBytes ++
          p.reasonBytes).length := by
        simp [List.length_append]; omega
      rw [hlen, List.take_left]
    refine ⟨hcrlf, hwr, ?_⟩
    exists UInt8.ofNat (48 + p.statusCode.toNat / 100),
           UInt8.ofNat (48 + (p.statusCode.toNat / 10) % 10),
           UInt8.ofNat (48 + p.statusCode.toNat % 10),
           p.reasonBytes
    refine ⟨⟨htoNat.1, htoNat.2, rfl⟩, hfmt.2.2, ?_⟩
    have hfmt' : p.statusLineBytes =
        httpVersionPrefixBytes ++ natToDecimalDigits p.statusCode.toNat ++
        spaceBytes ++ p.reasonBytes ++ [13, 10] := by
      rw [← hcrlfBytes]
      exact hfmt.1
    rw [hfmt', htake, hdigits]
  · have hspec := getPrebuiltStatusLine_meets_spec s
    have hnot : ∀ p : PrebuiltStatusLine, p.statusCode ≠ s := fun p hp => hex ⟨p, hp⟩
    rw [hspec.2 hnot]
    have hEmpty : (!([] : List UInt8).isEmpty) = false := rfl
    simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
    have hsNonneg : ¬ s < 0 := by omega
    have hint : intToDecimalBytes s = natToDecimalDigits s.toNat := by
      unfold intToDecimalBytes
      simp [hsNonneg]
    have htoNat : 100 ≤ s.toNat ∧ s.toNat ≤ 599 := by omega
    have h3 := natToDecimalDigits_three_digits htoNat.1 htoNat.2
    rcases h3 with ⟨_, _, hdigits⟩
    have hdigitsWritable : isHeaderTextWritable (natToDecimalDigits s.toNat) = true := by
      apply isHeaderTextWritable_allows_tab_and_vchar
      intro b hb
      have hd := natToDecimalDigits_all_digits s.toNat b hb
      exact Or.inr ⟨by omega, by omega⟩
    have hprefixWritable : isHeaderTextWritable httpVersionPrefixBytes = true := by decide
    have hspaceWritable : isHeaderTextWritable spaceBytes = true := by decide
    have hfullWritable : isHeaderTextWritable (httpVersionPrefixBytes ++ intToDecimalBytes s ++ spaceBytes) = true := by
      rw [hint]
      unfold isHeaderTextWritable
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨hprefixWritable, hdigitsWritable⟩, hspaceWritable⟩
    have hsuf : spaceCrlfBytes = spaceBytes ++ [13, 10] := rfl
    refine ⟨?_, hfullWritable, ?_⟩
    · rw [hsuf]
      simp [List.append_assoc]
    · exists UInt8.ofNat (48 + s.toNat / 100),
             UInt8.ofNat (48 + (s.toNat / 10) % 10),
             UInt8.ofNat (48 + s.toNat % 10),
             ([] : List UInt8)
      refine ⟨⟨htoNat.1, htoNat.2, rfl⟩, by decide, ?_⟩
      rw [hint, hdigits]
      simp

private theorem securityHeader_line_eq (sec : SecurityHeader) :
    serializeHeaderPair { name := sec.nameBytes, value := sec.valueBytes } ++ [13, 10] = sec.lineBytes := by
  cases sec <;> decide

private theorem hsts_line_eq :
    serializeHeaderPair { name := hstsNameBytes, value := hstsValueBytes } ++ [13, 10] = hstsLineBytes := by
  decide

private theorem emitHandlerHeaders_eq_flatten (headers : List HeaderPair) :
    emitHandlerHeaders headers =
      ((buildHandlerHeaderPairs headers).map (fun h => serializeHeaderPair h ++ [13, 10])).flatten := by
  induction headers with
  | nil => simp [emitHandlerHeaders, buildHandlerHeaderPairs]
  | cons hd tl ih =>
    unfold emitHandlerHeaders buildHandlerHeaderPairs
    by_cases hw : isHeaderWritable hd.name hd.value = true
    · by_cases hf : isFramingHeader hd.name = true
      · simp [hw, hf]
        exact ih
      · have hff : isFramingHeader hd.name = false := Bool.eq_false_iff.mpr hf
        simp only [hw, hff, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.and_true, List.filter_cons, List.map_cons, List.flatten_cons]
        have hcrlf : crlfBytes = [13, 10] := rfl
        unfold serializeHeaderPair
        rw [hcrlf, ih]
        unfold buildHandlerHeaderPairs
        simp only [serializeHeaderPair, List.append_assoc]
    · have hwf : isHeaderWritable hd.name hd.value = false := Bool.eq_false_iff.mpr hw
      simp [hwf]
      exact ih

private theorem stampSecurityHeaderList_eq_flatten (headers : List HeaderPair) (secs : List SecurityHeader) :
    stampSecurityHeaderList headers secs =
      ((secs.foldr
        (fun sec acc =>
          if findResponseHeaderIndex headers sec.nameBytes ≥ 0 then acc
          else { name := sec.nameBytes, value := sec.valueBytes } :: acc)
        []).map (fun h => serializeHeaderPair h ++ [13, 10])).flatten := by
  induction secs with
  | nil => simp [stampSecurityHeaderList]
  | cons sec rest ih =>
    unfold stampSecurityHeaderList
    simp only [List.foldr_cons]
    by_cases hpres : findResponseHeaderIndex headers sec.nameBytes ≥ 0
    · simp only [hpres, ↓reduceIte, List.nil_append]
      exact ih
    · simp only [hpres, ↓reduceIte, List.map_cons, List.flatten_cons]
      rw [securityHeader_line_eq sec, ih]

private theorem stampSecurityHeaders_eq_flatten (headers : List HeaderPair) (isDevelopment : Bool) :
    stampSecurityHeaders headers isDevelopment =
      ((buildSecurityHeaderPairs headers isDevelopment).map (fun h => serializeHeaderPair h ++ [13, 10])).flatten := by
  unfold stampSecurityHeaders buildSecurityHeaderPairs
  rw [List.map_append, List.flatten_append, stampSecurityHeaderList_eq_flatten]
  by_cases hc : (!isDevelopment && findResponseHeaderIndex headers hstsNameBytes < 0) = true
  · simp only [hc, ↓reduceIte, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [hsts_line_eq]
  · simp [hc]

theorem buildResponseHead_eq_joinCrlfLines
    (rawStatus : Int)
    (headers : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool) :
    buildResponseHead rawStatus headers bodyByteCount isDevelopment =
      joinCrlfLines
        (buildStatusLineContent rawStatus ::
         (buildEmittedHeaderPairs headers bodyByteCount isDevelopment).map serializeHeaderPair) := by
  unfold buildResponseHead joinCrlfLines buildEmittedHeaderPairs
  have hstatus := (statusLineContent_valid_and_crlf rawStatus).1
  rw [← hstatus]
  rw [emitHandlerHeaders_eq_flatten, stampSecurityHeaders_eq_flatten]
  have hclPrefix : contentLengthPrefixBytes = contentLengthNameBytes ++ colonSpaceBytes := by decide
  have hclEnd : doubleCrlfBytes = [13, 10] ++ [13, 10] := rfl
  rw [hclPrefix, hclEnd]
  simp only [List.map_cons, List.map_append, List.map_nil, List.map_map,
    List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil]
  unfold serializeHeaderPair
  simp [Function.comp_def, List.append_assoc]

/-! ### Theorems for `stampSecurityHeaders` (4 theorems) -/

theorem stampSecurityHeaders_omits_hsts_in_dev (headers : List HeaderPair) :
    ∀ h ∈ buildSecurityHeaderPairs headers true,
      eqIgnoreCaseBytes h.name hstsNameBytes = false := by
  unfold buildSecurityHeaderPairs
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  intro h hh
  have hsec : ∃ sec : SecurityHeader, h = { name := sec.nameBytes, value := sec.valueBytes } := by
    have hmem : ∀ secs : List SecurityHeader,
        h ∈ secs.foldr (fun sec acc =>
          if findResponseHeaderIndex headers sec.nameBytes ≥ 0 then acc
          else { name := sec.nameBytes, value := sec.valueBytes } :: acc) [] →
        ∃ sec : SecurityHeader, h = { name := sec.nameBytes, value := sec.valueBytes } := by
      intro secs hfold
      induction secs with
      | nil => simp at hfold
      | cons s rest ih =>
        simp only [List.foldr_cons] at hfold
        split at hfold
        · exact ih hfold
        · rcases List.mem_cons.mp hfold with rfl | htl
          · exact ⟨s, rfl⟩
          · exact ih htl
    exact hmem allSecurityHeaders hh
  rcases hsec with ⟨sec, rfl⟩
  cases sec <;> decide

theorem stampSecurityHeaders_stamps_hsts_outside_dev_when_absent
    (headers : List HeaderPair)
    (habs : ∀ h ∈ headers, eqIgnoreCaseBytes h.name hstsNameBytes = false) :
    { name := hstsNameBytes, value := hstsValueBytes } ∈ buildSecurityHeaderPairs headers false := by
  unfold buildSecurityHeaderPairs
  have hneg : findResponseHeaderIndex headers hstsNameBytes < 0 :=
    (findResponseHeaderIndex_neg_iff headers hstsNameBytes).mpr (fun h hh => Or.inl (habs h hh))
  simp [hneg]

theorem stampSecurityHeaders_no_duplicate_when_present
    (headers : List HeaderPair) (isDevelopment : Bool) (sec : SecurityHeader)
    (hpres : ∃ h ∈ headers, eqIgnoreCaseBytes h.name sec.nameBytes = true ∧ isHeaderWritable h.name h.value = true) :
    ∀ h ∈ buildSecurityHeaderPairs headers isDevelopment,
      eqIgnoreCaseBytes h.name sec.nameBytes = false := by
  unfold buildSecurityHeaderPairs
  intro h hh
  rw [List.mem_append] at hh
  rcases hh with hhsts | hsec
  · have hhstsEq : h = { name := hstsNameBytes, value := hstsValueBytes } := by
      split at hhsts
      · simp at hhsts; exact hhsts
      · simp at hhsts
    subst hhstsEq
    cases sec <;> decide
  · have hidx : findResponseHeaderIndex headers sec.nameBytes ≥ 0 :=
      (findResponseHeaderIndex_nonneg_iff headers sec.nameBytes).mpr hpres
    have hmem : ∀ secs : List SecurityHeader,
        h ∈ secs.foldr (fun s acc =>
          if findResponseHeaderIndex headers s.nameBytes ≥ 0 then acc
          else { name := s.nameBytes, value := s.valueBytes } :: acc) [] →
        ∃ s : SecurityHeader,
          findResponseHeaderIndex headers s.nameBytes < 0 ∧
          h = { name := s.nameBytes, value := s.valueBytes } := by
      intro secs hfold
      induction secs with
      | nil => simp at hfold
      | cons s rest ih =>
        simp only [List.foldr_cons] at hfold
        by_cases hs : findResponseHeaderIndex headers s.nameBytes ≥ 0
        · simp only [hs, ↓reduceIte] at hfold
          exact ih hfold
        · simp only [hs, ↓reduceIte] at hfold
          rcases List.mem_cons.mp hfold with rfl | htl
          · exact ⟨s, by omega, rfl⟩
          · exact ih htl
    rcases hmem allSecurityHeaders hsec with ⟨s, hsneg, rfl⟩
    by_cases heq : s = sec
    · subst heq; omega
    · cases s <;> cases sec <;> simp_all <;> decide

theorem stampSecurityHeaders_all_pairs_valid (headers : List HeaderPair) (isDevelopment : Bool) :
    ∀ h ∈ buildSecurityHeaderPairs headers isDevelopment,
      isHeaderWritable h.name h.value = true ∧ !isFramingHeader h.name = true := by
  unfold buildSecurityHeaderPairs
  intro h hh
  rw [List.mem_append] at hh
  rcases hh with hhsts | hsec
  · have hhstsEq : h = { name := hstsNameBytes, value := hstsValueBytes } := by
      split at hhsts
      · simp at hhsts; exact hhsts
      · simp at hhsts
    subst hhstsEq
    decide
  · have hmem : ∀ secs : List SecurityHeader,
        h ∈ secs.foldr (fun s acc =>
          if findResponseHeaderIndex headers s.nameBytes ≥ 0 then acc
          else { name := s.nameBytes, value := s.valueBytes } :: acc) [] →
        ∃ s : SecurityHeader, h = { name := s.nameBytes, value := s.valueBytes } := by
      intro secs hfold
      induction secs with
      | nil => simp at hfold
      | cons s rest ih =>
        simp only [List.foldr_cons] at hfold
        split at hfold
        · exact ih hfold
        · rcases List.mem_cons.mp hfold with rfl | htl
          · exact ⟨s, rfl⟩
          · exact ih htl
    rcases hmem allSecurityHeaders hsec with ⟨s, rfl⟩
    cases s <;> decide

theorem stampSecurityHeaders_dev_omits_hsts_prefix (headers : List HeaderPair) :
    stampSecurityHeaders headers true = stampSecurityHeaderList headers allSecurityHeaders := by
  unfold stampSecurityHeaders
  simp

theorem stampSecurityHeaders_non_dev_includes_hsts_when_absent
    (headers : List HeaderPair)
    (habs : ∀ h ∈ headers, eqIgnoreCaseBytes h.name hstsNameBytes = false) :
    stampSecurityHeaders headers false =
      hstsLineBytes ++ stampSecurityHeaderList headers allSecurityHeaders := by
  unfold stampSecurityHeaders
  have hneg : findResponseHeaderIndex headers hstsNameBytes < 0 :=
    (findResponseHeaderIndex_neg_iff headers hstsNameBytes).mpr (fun h hh => Or.inl (habs h hh))
  simp [hneg]

/-! ### Theorems for `emitStatusLine` (3 theorems) -/

theorem emitStatusLine_uses_prebuilt_when_available (p : PrebuiltStatusLine) :
    emitStatusLine p.statusCode = p.statusLineBytes := by
  unfold emitStatusLine
  have hrange := prebuiltStatusLine_code_in_range p
  have hsend : getSendableStatus p.statusCode = p.statusCode :=
    (getSendableStatus_meets_spec p.statusCode).2.1 hrange
  rw [hsend, prebuiltStatusLine_matches_entry p]
  have hne : (!p.statusLineBytes.isEmpty) = true := by cases p <;> decide
  simp only [hne, ↓reduceIte]

theorem emitStatusLine_fallback_format {s : Int}
    (hlo : 100 ≤ s) (hhi : s ≤ 599)
    (hnot : ∀ p : PrebuiltStatusLine, p.statusCode ≠ s) :
    emitStatusLine s = httpVersionPrefixBytes ++ natToDecimalDigits s.toNat ++ spaceCrlfBytes := by
  unfold emitStatusLine
  have hsend : getSendableStatus s = s :=
    (getSendableStatus_meets_spec s).2.1 ⟨hlo, hhi⟩
  have hpb : getPrebuiltStatusLine s = [] := (getPrebuiltStatusLine_meets_spec s).2 hnot
  rw [hsend, hpb]
  have hnonneg : ¬ s < 0 := by omega
  have hint : intToDecimalBytes s = natToDecimalDigits s.toNat := by
    unfold intToDecimalBytes
    simp [hnonneg]
  rw [hint]
  rfl

theorem emitStatusLine_meets_format_spec (rawStatus : Int) :
    ∃ d0 d1 d2 reason,
      IsThreeDigitCode [d0, d1, d2] (getSendableStatus rawStatus).toNat ∧
      isHeaderTextWritable reason = true ∧
      emitStatusLine rawStatus =
        httpVersionPrefixBytes ++ [d0, d1, d2] ++ spaceBytes ++ reason ++ crlfBytes := by
  have ⟨hcrlf, _, d0, d1, d2, reason, h3, hrWr, hstEq⟩ := statusLineContent_valid_and_crlf rawStatus
  refine ⟨d0, d1, d2, reason, h3, hrWr, ?_⟩
  rw [← hcrlf, hstEq]
  rfl

/-! ### Theorems for `buildResponseHead` & Full Spec Soundness (7 theorems) -/

theorem buildResponseHead_nonempty
    (rawStatus : Int) (headers : List HeaderPair) (bodyByteCount : Nat) (isDevelopment : Bool) :
    0 < (buildResponseHead rawStatus headers bodyByteCount isDevelopment).length := by
  unfold buildResponseHead
  simp only [List.length_append]
  have hcl : 0 < doubleCrlfBytes.length := by decide
  omega

theorem buildResponseHead_ends_with_double_crlf
    (rawStatus : Int) (headers : List HeaderPair) (bodyByteCount : Nat) (isDevelopment : Bool) :
    ∃ pfx, buildResponseHead rawStatus headers bodyByteCount isDevelopment = pfx ++ doubleCrlfBytes := by
  unfold buildResponseHead
  exact ⟨emitStatusLine rawStatus ++ emitHandlerHeaders headers ++
    stampSecurityHeaders headers isDevelopment ++ contentLengthPrefixBytes ++
    natToDecimalDigits bodyByteCount, by simp [List.append_assoc]⟩

private theorem securityHeader_all_in_list (sec : SecurityHeader) :
    sec ∈ allSecurityHeaders := by
  cases sec <;> decide

private theorem contentLength_header_writable (n : Nat) :
    isHeaderWritable contentLengthNameBytes (natToDecimalDigits n) = true := by
  unfold isHeaderWritable
  have htok : isTokenBytes contentLengthNameBytes = true := by decide
  have hwr : isHeaderTextWritable (natToDecimalDigits n) = true := by
    apply isHeaderTextWritable_allows_tab_and_vchar
    intro b hb
    have hd := natToDecimalDigits_all_digits n b hb
    exact Or.inr ⟨by omega, by omega⟩
  simp [htok, hwr]

theorem buildEmittedHeaderPairs_no_transfer_encoding
    (headers : List HeaderPair) (bodyByteCount : Nat) (isDevelopment : Bool) :
    headerCountByName (buildEmittedHeaderPairs headers bodyByteCount isDevelopment) transferEncodingNameBytes = 0 := by
  unfold headerCountByName buildEmittedHeaderPairs
  simp only [List.filter_append, List.length_append]
  have h1 : (buildHandlerHeaderPairs headers).filter (fun h => eqIgnoreCaseBytes h.name transferEncodingNameBytes) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h hh
    unfold buildHandlerHeaderPairs at hh
    rw [List.mem_filter] at hh
    have hnf : isFramingHeader h.name = false := by
      have := hh.2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.2
    unfold isFramingHeader at hnf
    simp only [Bool.or_eq_false_iff] at hnf
    simp [hnf.2]
  have h2 : (buildSecurityHeaderPairs headers isDevelopment).filter (fun h => eqIgnoreCaseBytes h.name transferEncodingNameBytes) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h hh
    have hnf : isFramingHeader h.name = false := by
      have := (stampSecurityHeaders_all_pairs_valid headers isDevelopment h hh).2
      simp at this
      exact this
    unfold isFramingHeader at hnf
    simp only [Bool.or_eq_false_iff] at hnf
    simp [hnf.2]
  have h3 : eqIgnoreCaseBytes contentLengthNameBytes transferEncodingNameBytes = false := by decide
  simp [h1, h2, h3]

theorem buildEmittedHeaderPairs_exactly_one_content_length
    (headers : List HeaderPair) (bodyByteCount : Nat) (isDevelopment : Bool) :
    headerCountByName (buildEmittedHeaderPairs headers bodyByteCount isDevelopment) contentLengthNameBytes = 1 := by
  unfold headerCountByName buildEmittedHeaderPairs
  simp only [List.filter_append, List.length_append]
  have h1 : (buildHandlerHeaderPairs headers).filter (fun h => eqIgnoreCaseBytes h.name contentLengthNameBytes) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h hh
    unfold buildHandlerHeaderPairs at hh
    rw [List.mem_filter] at hh
    have hnf : isFramingHeader h.name = false := by
      have := hh.2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.2
    unfold isFramingHeader at hnf
    simp only [Bool.or_eq_false_iff] at hnf
    simp [hnf.1]
  have h2 : (buildSecurityHeaderPairs headers isDevelopment).filter (fun h => eqIgnoreCaseBytes h.name contentLengthNameBytes) = [] := by
    rw [List.filter_eq_nil_iff]
    intro h hh
    have hnf : isFramingHeader h.name = false := by
      have := (stampSecurityHeaders_all_pairs_valid headers isDevelopment h hh).2
      simp at this
      exact this
    unfold isFramingHeader at hnf
    simp only [Bool.or_eq_false_iff] at hnf
    simp [hnf.1]
  have h3 : eqIgnoreCaseBytes contentLengthNameBytes contentLengthNameBytes = true := by decide
  simp [h1, h2, h3]

theorem buildEmittedHeaderPairs_all_valid
    (headers : List HeaderPair) (bodyByteCount : Nat) (isDevelopment : Bool) :
    ∀ h ∈ buildEmittedHeaderPairs headers bodyByteCount isDevelopment,
      isTokenBytes h.name = true ∧ isHeaderTextWritable h.value = true := by
  unfold buildEmittedHeaderPairs
  intro h hh
  rw [List.mem_append, List.mem_append] at hh
  rcases hh with (hh | hs) | hcl
  · unfold buildHandlerHeaderPairs at hh
    rw [List.mem_filter] at hh
    have hw : isHeaderWritable h.name h.value = true := (Bool.and_eq_true .. |>.mp hh.2).1
    exact Bool.and_eq_true .. |>.mp hw
  · have hw := (stampSecurityHeaders_all_pairs_valid headers isDevelopment h hs).1
    exact Bool.and_eq_true .. |>.mp hw
  · simp only [List.mem_singleton] at hcl
    subst hcl
    exact Bool.and_eq_true .. |>.mp (contentLength_header_writable bodyByteCount)

theorem buildResponseHead_meets_spec
    (rawStatus : Int)
    (headers : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool) :
    ResponseHeadSpec rawStatus headers bodyByteCount isDevelopment
      (buildResponseHead rawStatus headers bodyByteCount isDevelopment) := by
  refine ⟨buildStatusLineContent rawStatus, getSendableStatus rawStatus,
          buildEmittedHeaderPairs headers bodyByteCount isDevelopment, ?_⟩
  have hjoin := buildResponseHead_eq_joinCrlfLines rawStatus headers bodyByteCount isDevelopment
  have ⟨_, hstWr, d0, d1, d2, reason, h3, hrWr, hstEq⟩ := statusLineContent_valid_and_crlf rawStatus
  have hdecomp : DecomposesAsValidHead
      (buildResponseHead rawStatus headers bodyByteCount isDevelopment)
      (buildStatusLineContent rawStatus)
      (buildEmittedHeaderPairs headers bodyByteCount isDevelopment) :=
    ⟨hjoin, hstWr, buildEmittedHeaderPairs_all_valid headers bodyByteCount isDevelopment⟩
  refine ⟨hdecomp, getSendableStatus_meets_spec rawStatus,
          ⟨d0, d1, d2, reason, h3, hrWr, hstEq⟩,
          buildEmittedHeaderPairs_no_transfer_encoding headers bodyByteCount isDevelopment,
          buildEmittedHeaderPairs_exactly_one_content_length headers bodyByteCount isDevelopment, ?_, ?_, ?_, ?_⟩
  · refine ⟨natToDecimalDigits bodyByteCount, ?_, natToDecimalDigits_meets_spec bodyByteCount⟩
    unfold buildEmittedHeaderPairs
    simp [List.getLast?_append]
  · unfold buildEmittedHeaderPairs buildHandlerHeaderPairs
    dsimp only
    rw [List.append_assoc, List.take_left]
  · intro sec
    constructor
    · by_cases hpres : ∃ h ∈ headers, eqIgnoreCaseBytes h.name sec.nameBytes = true ∧ isHeaderWritable h.name h.value = true
      · rcases hpres with ⟨h, hh, hmatch, hw⟩
        have hnf : isFramingHeader h.name = false := by
          unfold isFramingHeader
          have h1 : eqIgnoreCaseBytes h.name contentLengthNameBytes = false := by
            by_cases hcon : eqIgnoreCaseBytes h.name contentLengthNameBytes = true
            · have hm' : eqIgnoreCaseBytes sec.nameBytes h.name = true := by
                rw [eqIgnoreCaseBytes_symm]; exact hmatch
              have ht := eqIgnoreCaseBytes_trans hm' hcon
              have hne : eqIgnoreCaseBytes sec.nameBytes contentLengthNameBytes = false := by
                cases sec <;> decide
              rw [hne] at ht
              cases ht
            · exact Bool.eq_false_iff.mpr hcon
          have h2 : eqIgnoreCaseBytes h.name transferEncodingNameBytes = false := by
            by_cases hcon : eqIgnoreCaseBytes h.name transferEncodingNameBytes = true
            · have hm' : eqIgnoreCaseBytes sec.nameBytes h.name = true := by
                rw [eqIgnoreCaseBytes_symm]; exact hmatch
              have ht := eqIgnoreCaseBytes_trans hm' hcon
              have hne : eqIgnoreCaseBytes sec.nameBytes transferEncodingNameBytes = false := by
                cases sec <;> decide
              rw [hne] at ht
              cases ht
            · exact Bool.eq_false_iff.mpr hcon
          simp [h1, h2]
        refine ⟨h, ?_, hmatch⟩
        unfold buildEmittedHeaderPairs buildHandlerHeaderPairs
        rw [List.mem_append, List.mem_append]
        left; left
        rw [List.mem_filter]
        exact ⟨hh, by simp [hw, hnf]⟩
      · have habs : ∀ h ∈ headers, eqIgnoreCaseBytes h.name sec.nameBytes = false ∨ isHeaderWritable h.name h.value = false := by
          intro h hh
          by_cases hm : eqIgnoreCaseBytes h.name sec.nameBytes = true
          · by_cases hw : isHeaderWritable h.name h.value = true
            · exact False.elim (hpres ⟨h, hh, hm, hw⟩)
            · exact Or.inr (Bool.eq_false_iff.mpr hw)
          · exact Or.inl (Bool.eq_false_iff.mpr hm)
        have hneg : findResponseHeaderIndex headers sec.nameBytes < 0 :=
          (findResponseHeaderIndex_neg_iff headers sec.nameBytes).mpr habs
        have hinSec : { name := sec.nameBytes, value := sec.valueBytes } ∈
            buildSecurityHeaderPairs headers isDevelopment := by
          unfold buildSecurityHeaderPairs
          rw [List.mem_append]
          right
          have hfold : ∀ secs : List SecurityHeader, sec ∈ secs →
              findResponseHeaderIndex headers sec.nameBytes < 0 →
              ({ name := sec.nameBytes, value := sec.valueBytes } : HeaderPair) ∈
                secs.foldr (fun (s : SecurityHeader) (acc : List HeaderPair) =>
                  if findResponseHeaderIndex headers s.nameBytes ≥ 0 then acc
                  else ({ name := s.nameBytes, value := s.valueBytes } : HeaderPair) :: acc) [] := by
            intro secs hsin hneg'
            induction secs with
            | nil => simp at hsin
            | cons s rest ih =>
              simp only [List.foldr_cons]
              rcases List.mem_cons.mp hsin with rfl | hrest
              · have hnot : ¬ (findResponseHeaderIndex headers sec.nameBytes ≥ 0) := by omega
                simp [hnot]
              · split
                · exact ih hrest
                · exact List.mem_cons_of_mem _ (ih hrest)
          exact hfold allSecurityHeaders (securityHeader_all_in_list sec) hneg
        have hinEmit : { name := sec.nameBytes, value := sec.valueBytes } ∈
            buildEmittedHeaderPairs headers bodyByteCount isDevelopment := by
          unfold buildEmittedHeaderPairs
          rw [List.mem_append, List.mem_append]
          exact Or.inl (Or.inr hinSec)
        refine ⟨{ name := sec.nameBytes, value := sec.valueBytes }, hinEmit, eqIgnoreCaseBytes_refl _⟩
    · intro habs
      have hneg : findResponseHeaderIndex headers sec.nameBytes < 0 :=
        (findResponseHeaderIndex_neg_iff headers sec.nameBytes).mpr (fun h hh => Or.inl (habs h hh))
      unfold buildEmittedHeaderPairs
      rw [List.mem_append, List.mem_append]
      left; right
      unfold buildSecurityHeaderPairs
      rw [List.mem_append]
      right
      have hfold : ∀ secs : List SecurityHeader, sec ∈ secs →
          findResponseHeaderIndex headers sec.nameBytes < 0 →
          ({ name := sec.nameBytes, value := sec.valueBytes } : HeaderPair) ∈
            secs.foldr (fun (s : SecurityHeader) (acc : List HeaderPair) =>
              if findResponseHeaderIndex headers s.nameBytes ≥ 0 then acc
              else ({ name := s.nameBytes, value := s.valueBytes } : HeaderPair) :: acc) [] := by
        intro secs hsin hneg'
        induction secs with
        | nil => simp at hsin
        | cons s rest ih =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hsin with rfl | hrest
          · have hnot : ¬ (findResponseHeaderIndex headers sec.nameBytes ≥ 0) := by omega
            simp [hnot]
          · split
            · exact ih hrest
            · exact List.mem_cons_of_mem _ (ih hrest)
      exact hfold allSecurityHeaders (securityHeader_all_in_list sec) hneg
  · constructor
    · intro hnotDev
      have hdevFalse : isDevelopment = false := by cases isDevelopment <;> simp_all
      subst hdevFalse
      constructor
      · by_cases hpres : ∃ h ∈ headers, eqIgnoreCaseBytes h.name hstsNameBytes = true ∧ isHeaderWritable h.name h.value = true
        · rcases hpres with ⟨h, hh, hmatch, hw⟩
          have hnf : isFramingHeader h.name = false := by
            unfold isFramingHeader
            have h1 : eqIgnoreCaseBytes h.name contentLengthNameBytes = false := by
              by_cases hcon : eqIgnoreCaseBytes h.name contentLengthNameBytes = true
              · have hm' : eqIgnoreCaseBytes hstsNameBytes h.name = true := by
                  rw [eqIgnoreCaseBytes_symm]; exact hmatch
                have ht := eqIgnoreCaseBytes_trans hm' hcon
                have hne : eqIgnoreCaseBytes hstsNameBytes contentLengthNameBytes = false := by decide
                rw [hne] at ht
                cases ht
              · exact Bool.eq_false_iff.mpr hcon
            have h2 : eqIgnoreCaseBytes h.name transferEncodingNameBytes = false := by
              by_cases hcon : eqIgnoreCaseBytes h.name transferEncodingNameBytes = true
              · have hm' : eqIgnoreCaseBytes hstsNameBytes h.name = true := by
                  rw [eqIgnoreCaseBytes_symm]; exact hmatch
                have ht := eqIgnoreCaseBytes_trans hm' hcon
                have hne : eqIgnoreCaseBytes hstsNameBytes transferEncodingNameBytes = false := by decide
                rw [hne] at ht
                cases ht
              · exact Bool.eq_false_iff.mpr hcon
            simp [h1, h2]
          refine ⟨h, ?_, hmatch⟩
          unfold buildEmittedHeaderPairs buildHandlerHeaderPairs
          rw [List.mem_append, List.mem_append]
          left; left
          rw [List.mem_filter]
          exact ⟨hh, by simp [hw, hnf]⟩
        · have habs : ∀ h ∈ headers, eqIgnoreCaseBytes h.name hstsNameBytes = false ∨ isHeaderWritable h.name h.value = false := by
            intro h hh
            by_cases hm : eqIgnoreCaseBytes h.name hstsNameBytes = true
            · by_cases hw : isHeaderWritable h.name h.value = true
              · exact False.elim (hpres ⟨h, hh, hm, hw⟩)
              · exact Or.inr (Bool.eq_false_iff.mpr hw)
            · exact Or.inl (Bool.eq_false_iff.mpr hm)
          have hneg : findResponseHeaderIndex headers hstsNameBytes < 0 :=
            (findResponseHeaderIndex_neg_iff headers hstsNameBytes).mpr habs
          have hinSec : { name := hstsNameBytes, value := hstsValueBytes } ∈
              buildSecurityHeaderPairs headers false := by
            unfold buildSecurityHeaderPairs
            simp [hneg]
          have hinEmit : { name := hstsNameBytes, value := hstsValueBytes } ∈
              buildEmittedHeaderPairs headers bodyByteCount false := by
            unfold buildEmittedHeaderPairs
            rw [List.mem_append, List.mem_append]
            exact Or.inl (Or.inr hinSec)
          exact ⟨{ name := hstsNameBytes, value := hstsValueBytes }, hinEmit, eqIgnoreCaseBytes_refl _⟩
      · intro habs
        unfold buildEmittedHeaderPairs
        rw [List.mem_append, List.mem_append]
        left; right
        exact stampSecurityHeaders_stamps_hsts_outside_dev_when_absent headers habs
    · intro hdev habs
      subst hdev
      unfold headerCountByName buildEmittedHeaderPairs
      simp only [List.filter_append, List.length_append]
      have h1 : (buildHandlerHeaderPairs headers).filter (fun h => eqIgnoreCaseBytes h.name hstsNameBytes) = [] := by
        rw [List.filter_eq_nil_iff]
        intro h hh
        unfold buildHandlerHeaderPairs at hh
        rw [List.mem_filter] at hh
        simp [habs h hh.1]
      have h2 : (buildSecurityHeaderPairs headers true).filter (fun h => eqIgnoreCaseBytes h.name hstsNameBytes) = [] := by
        rw [List.filter_eq_nil_iff]
        intro h hh
        simp [stampSecurityHeaders_omits_hsts_in_dev headers h hh]
      have h3 : eqIgnoreCaseBytes contentLengthNameBytes hstsNameBytes = false := by decide
      simp [h1, h2, h3]

/-- An unwritable security header in `header_pairs` is dropped in the handler loop and no longer
    suppresses stamping the default security header. -/
theorem buildResponseHead_unwritable_security_header_still_stamps :
    let badHeaders := [{ name := chs ['x','-','f','r','a','m','e','-','o','p','t','i','o','n','s'],
                         value := chs ['D','E','N','Y','\r','\n','X','-','I','n','j','e','c','t','e','d',':',' ','1'] }]
    headerCountByName (buildEmittedHeaderPairs badHeaders 0 false)
      (chs ['x','-','f','r','a','m','e','-','o','p','t','i','o','n','s']) = 1 := by
  decide

/-! ### Send-Path Refusal Latch (`write_the_header_to_the_response` / `send_the_response_to_the_client_with_head_buffer`) -/

theorem writeHeaderToResponse_latch_monotone (st : ResponseState) (name value : List UInt8)
    (h : st.hasUnwritableHeader = true) :
    (writeHeaderToResponse st name value).hasUnwritableHeader = true := by
  unfold writeHeaderToResponse
  split
  · rfl
  · split <;> exact h

theorem writeHeadersToResponse_latch_monotone (st : ResponseState) (pairs : List HeaderPair)
    (h : st.hasUnwritableHeader = true) :
    (writeHeadersToResponse st pairs).hasUnwritableHeader = true := by
  induction pairs generalizing st with
  | nil => exact h
  | cons p rest ih =>
    exact ih (writeHeaderToResponse st p.name p.value) (writeHeaderToResponse_latch_monotone st p.name p.value h)

theorem writeHeadersToResponse_unwritable_latches (st : ResponseState) (pairs : List HeaderPair)
    (hbad : ∃ p ∈ pairs, isHeaderWritable p.name p.value = false) :
    (writeHeadersToResponse st pairs).hasUnwritableHeader = true := by
  induction pairs generalizing st with
  | nil =>
    rcases hbad with ⟨_, hm, _⟩
    cases hm
  | cons p rest ih =>
    rcases hbad with ⟨q, hmem, hq⟩
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hlat : (writeHeaderToResponse st q.name q.value).hasUnwritableHeader = true := by
        simp [writeHeaderToResponse, hq]
      exact writeHeadersToResponse_latch_monotone _ rest hlat
    · exact ih (writeHeaderToResponse st p.name p.value) ⟨q, hrest, hq⟩

theorem sendResponseHeadAndBody_unwritable_refuses_with_500
    (st : ResponseState) (pairs : List HeaderPair) (isDevelopment : Bool)
    (hbad : st.hasUnwritableHeader = true ∨ ∃ p ∈ pairs, isHeaderWritable p.name p.value = false) :
    sendResponseHeadAndBody (writeHeadersToResponse st pairs) isDevelopment =
      (responseRefusalHeadBytes, []) := by
  have hlatch : (writeHeadersToResponse st pairs).hasUnwritableHeader = true := by
    rcases hbad with h1 | h2
    · exact writeHeadersToResponse_latch_monotone st pairs h1
    · exact writeHeadersToResponse_unwritable_latches st pairs h2
  simp [sendResponseHeadAndBody, hlatch]

theorem sendResponseHeadAndBody_clean_meets_spec
    (st : ResponseState) (isDevelopment : Bool)
    (hclean : st.hasUnwritableHeader = false) :
    let (head, body) := sendResponseHeadAndBody st isDevelopment
    ResponseHeadSpec st.status st.headers st.body.length isDevelopment head ∧
    body = st.body := by
  simp only [sendResponseHeadAndBody, hclean, Bool.false_eq_true, ↓reduceIte]
  exact ⟨buildResponseHead_meets_spec st.status st.headers st.body.length isDevelopment, trivial⟩

/-! ### Uniqueness / Anti-Confusion of Line Decomposition -/

private theorem not_crlf_in_writable {bs : List UInt8} (h : isHeaderTextWritable bs = true) :
    ¬ (13 ∈ bs) ∧ ¬ (10 ∈ bs) := by
  constructor
  · intro h13
    have := isHeaderTextWritable_rejects_crlf_nul_del bs (Or.inr (Or.inr (Or.inl h13)))
    rw [h] at this
    cases this
  · intro h10
    have := isHeaderTextWritable_rejects_crlf_nul_del bs (Or.inr (Or.inl h10))
    rw [h] at this
    cases this

private theorem not_colon_in_token {bs : List UInt8} (h : isTokenBytes bs = true) :
    ¬ (58 ∈ bs) := by
  intro h58
  have := isTokenBytes_rejects_empty_and_delimiters bs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h58)))))
  rw [h] at this
  cases this

private theorem append_crlf_prefix_eq {a b x y : List UInt8}
    (ha13 : ¬ (13 ∈ a)) (hb13 : ¬ (13 ∈ b))
    (heq : a ++ [13, 10] ++ x = b ++ [13, 10] ++ y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with _ heq1
      injection heq1 with _ heq2
      exact ⟨rfl, heq2⟩
    | cons b0 bs =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with hb0 _
      exfalso
      apply hb13
      rw [← hb0]
      exact List.mem_cons_self ..
  | cons a0 as ih =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with ha0 _
      exfalso
      apply ha13
      rw [ha0]
      exact List.mem_cons_self ..
    | cons b0 bs =>
      simp only [List.cons_append] at heq
      injection heq with h0 hrest
      subst h0
      have ha13' : ¬ (13 ∈ as) := fun hm => ha13 (List.mem_cons_of_mem _ hm)
      have hb13' : ¬ (13 ∈ bs) := fun hm => hb13 (List.mem_cons_of_mem _ hm)
      have ⟨has, hxy⟩ := ih ha13' hb13' hrest
      exact ⟨congrArg (a0 :: ·) has, hxy⟩

private theorem serializeHeaderPair_injective {h1 h2 : HeaderPair}
    (hw1 : isTokenBytes h1.name = true) (hw2 : isTokenBytes h2.name = true)
    (heq : serializeHeaderPair h1 = serializeHeaderPair h2) : h1 = h2 := by
  unfold serializeHeaderPair at heq
  have hsep : colonSpaceBytes = [58, 32] := rfl
  rw [hsep] at heq
  have hc1 := not_colon_in_token hw1
  have hc2 := not_colon_in_token hw2
  have aux : ∀ a b x y : List UInt8, ¬ (58 ∈ a) → ¬ (58 ∈ b) →
      a ++ [58, 32] ++ x = b ++ [58, 32] ++ y → a = b ∧ x = y := by
    intro a
    induction a with
    | nil =>
      intro b x y _ hbc he
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons_append] at he
        injection he with _ he1
        injection he1 with _ he2
        exact ⟨rfl, he2⟩
      | cons b0 bs =>
        simp only [List.nil_append, List.cons_append] at he
        injection he with h0 _
        exfalso; apply hbc; rw [← h0]; exact List.mem_cons_self ..
    | cons a0 as ih =>
      intro b x y hac hbc he
      cases b with
      | nil =>
        simp only [List.nil_append, List.cons_append] at he
        injection he with h0 _
        exfalso; apply hac; rw [h0]; exact List.mem_cons_self ..
      | cons b0 bs =>
        simp only [List.cons_append] at he
        injection he with h0 hrest
        subst h0
        have ⟨has, hxy⟩ := ih bs x y
          (fun hm => hac (List.mem_cons_of_mem _ hm))
          (fun hm => hbc (List.mem_cons_of_mem _ hm)) hrest
        exact ⟨congrArg (a0 :: ·) has, hxy⟩
  have ⟨hn, hv⟩ := aux h1.name h2.name h1.value h2.value hc1 hc2 (by simpa [List.append_assoc] using heq)
  cases h1; cases h2; simp_all

private theorem joinCrlfLines_length_ge_two (l : List (List UInt8)) :
    2 ≤ (joinCrlfLines l).length := by
  unfold joinCrlfLines
  simp

private theorem joinCrlfLines_cons (x : List UInt8) (xs : List (List UInt8)) :
    joinCrlfLines (x :: xs) = x ++ [13, 10] ++ joinCrlfLines xs := by
  unfold joinCrlfLines
  simp [List.append_assoc]

private theorem joinCrlfLines_injective (l1 l2 : List (List UInt8))
    (h1 : ∀ x ∈ l1, ¬ (13 ∈ x)) (h2 : ∀ x ∈ l2, ¬ (13 ∈ x))
    (heq : joinCrlfLines l1 = joinCrlfLines l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      exfalso
      have hlen := congrArg List.length heq
      have h0 : (joinCrlfLines []).length = 2 := by unfold joinCrlfLines; simp
      rw [joinCrlfLines_cons] at hlen
      have hge := joinCrlfLines_length_ge_two ys
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  | cons x xs ih =>
    cases l2 with
    | nil =>
      exfalso
      have hlen := congrArg List.length heq
      have h0 : (joinCrlfLines []).length = 2 := by unfold joinCrlfLines; simp
      rw [joinCrlfLines_cons] at hlen
      have hge := joinCrlfLines_length_ge_two xs
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    | cons y ys =>
      rw [joinCrlfLines_cons, joinCrlfLines_cons] at heq
      have hx13 : ¬ (13 ∈ x) := h1 x (List.mem_cons_self ..)
      have hy13 : ¬ (13 ∈ y) := h2 y (List.mem_cons_self ..)
      have ⟨hxy, hrest⟩ := append_crlf_prefix_eq hx13 hy13 heq
      have hxs : xs = ys := ih ys
        (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
        hrest
      rw [hxy, hxs]

theorem decomposesAsValidHead_unique
    {bs st1 st2 : List UInt8} {hs1 hs2 : List HeaderPair}
    (d1 : DecomposesAsValidHead bs st1 hs1)
    (d2 : DecomposesAsValidHead bs st2 hs2) :
    st1 = st2 ∧ hs1 = hs2 := by
  rcases d1 with ⟨hj1, hst1, hh1⟩
  rcases d2 with ⟨hj2, hst2, hh2⟩
  have h13 : ∀ (st : List UInt8) (hs : List HeaderPair),
      isHeaderTextWritable st = true →
      (∀ h ∈ hs, isTokenBytes h.name = true ∧ isHeaderTextWritable h.value = true) →
      ∀ line ∈ (st :: hs.map serializeHeaderPair), ¬ (13 ∈ line) := by
    intro st hs hst hh line hmem
    rcases List.mem_cons.mp hmem with rfl | hmap
    · exact (not_crlf_in_writable hst).1
    · rcases List.mem_map.mp hmap with ⟨h, hhm, rfl⟩
      have ⟨htok, hval⟩ := hh h hhm
      unfold serializeHeaderPair
      intro hmem13
      rw [List.mem_append, List.mem_append] at hmem13
      rcases hmem13 with (hn13 | hsep13) | hv13
      · have := isTokenBytes_rejects_empty_and_delimiters h.name (Or.inr (Or.inr (Or.inr (Or.inl hn13))))
        rw [htok] at this; cases this
      · have : ¬ (13 ∈ colonSpaceBytes) := by decide
        exact this hsep13
      · exact (not_crlf_in_writable hval).1 hv13
  have hlines := joinCrlfLines_injective
    (st1 :: hs1.map serializeHeaderPair)
    (st2 :: hs2.map serializeHeaderPair)
    (h13 st1 hs1 hst1 hh1)
    (h13 st2 hs2 hst2 hh2)
    (hj1.symm.trans hj2)
  injection hlines with hst hmaps
  refine ⟨hst, ?_⟩
  have hmapInj : ∀ (l1 l2 : List HeaderPair),
      (∀ h ∈ l1, isTokenBytes h.name = true) →
      (∀ h ∈ l2, isTokenBytes h.name = true) →
      l1.map serializeHeaderPair = l2.map serializeHeaderPair → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ hm
      cases l2 with
      | nil => rfl
      | cons _ _ => simp at hm
    | cons a as ih =>
      intro l2 ha hb hm
      cases l2 with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons] at hm
        injection hm with hab hbs
        have hpair := serializeHeaderPair_injective
          (ha a (List.mem_cons_self ..))
          (hb b (List.mem_cons_self ..)) hab
        have htail := ih bs
          (fun h hh => ha h (List.mem_cons_of_mem _ hh))
          (fun h hh => hb h (List.mem_cons_of_mem _ hh)) hbs
        rw [hpair, htail]
  exact hmapInj hs1 hs2 (fun h hh => (hh1 h hh).1) (fun h hh => (hh2 h hh).1) hmaps

/-! ## 4. Conformance Vectors -/

structure StatusVector where
  rawStatus : Int
  expectedSendable : Int
  expectedPrebuilt : List UInt8
  deriving Repr

structure BuildHeadVector where
  status : Int
  headers : List HeaderPair
  bodyByteCount : Nat
  isDevelopment : Bool
  expectedHead : List UInt8
  deriving Repr

def mkStatusVector (s : Int) : StatusVector :=
  { rawStatus := s
  , expectedSendable := getSendableStatus s
  , expectedPrebuilt := getPrebuiltStatusLine s
  }

def mkBuildHeadVector
    (status : Int)
    (headers : List HeaderPair)
    (bodyByteCount : Nat)
    (isDevelopment : Bool) : BuildHeadVector :=
  { status := status
  , headers := headers
  , bodyByteCount := bodyByteCount
  , isDevelopment := isDevelopment
  , expectedHead := buildResponseHead status headers bodyByteCount isDevelopment
  }

def curatedStatusCodes : List Int :=
  [ -2147483648, -1000, -1, 0, 1, 99, 100, 101, 102, 199
  , 200, 201, 202, 203, 204, 205, 206, 299
  , 300, 301, 302, 303, 304, 307, 308, 399
  , 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 418, 421, 422, 426, 429, 431, 451, 499
  , 500, 501, 502, 503, 504, 505, 511, 599
  , 600, 601, 999, 2147483647
  ]

def prebuiltNeighborCodes : List Int :=
  allPrebuiltStatusLines.flatMap (fun p => [p.statusCode - 1, p.statusCode, p.statusCode + 1])

def dedupInts : List Int → List Int
  | [] => []
  | x :: xs =>
    let rest := dedupInts xs
    if rest.contains x then rest else x :: rest

def statusVectors : List StatusVector :=
  (dedupInts (curatedStatusCodes ++ prebuiltNeighborCodes)).map mkStatusVector

private def hdr (n v : String) : HeaderPair :=
  { name := bytesOf n, value := bytesOf v }

private def hdrBytes (n v : List UInt8) : HeaderPair :=
  { name := n, value := v }

def curatedBuildHeadVectors : List BuildHeadVector :=
  [ mkBuildHeadVector 0 [] 0 false
  , mkBuildHeadVector 0 [] 0 true
  , mkBuildHeadVector (-1) [] 12 false
  , mkBuildHeadVector (-2147483648) [] 0 false
  , mkBuildHeadVector 99 [] 5 true
  , mkBuildHeadVector 600 [] 5 false
  , mkBuildHeadVector 2147483647 [] 0 true
  , mkBuildHeadVector 100 [] 0 false
  , mkBuildHeadVector 200 [] 0 false
  , mkBuildHeadVector 200 [] 0 true
  , mkBuildHeadVector 204 [] 0 false
  , mkBuildHeadVector 304 [] 0 true
  , mkBuildHeadVector 418 [] 77 false
  , mkBuildHeadVector 418 [] 77 true
  , mkBuildHeadVector 599 [] 12345 false
  -- Framing headers dropped in every casing
  , mkBuildHeadVector 200 [hdr "content-length" "999"] 0 true
  , mkBuildHeadVector 200 [hdr "Content-Length" "999", hdr "Transfer-Encoding" "chunked"] 42 false
  , mkBuildHeadVector 201 [hdr "CONTENT-LENGTH" "1", hdr "TRANSFER-ENCODING" "gzip, chunked", hdr "content-type" "application/json"] 15 false
  , mkBuildHeadVector 200 [hdr "x-custom" "ok", hdr "content-length" "777", hdr "transfer-encoding" "chunked", hdr "x-after" "yes"] 3 true
  -- Security headers present (no duplicate stamped) vs absent (stamped)
  , mkBuildHeadVector 200 [hdr "x-frame-options" "SAMEORIGIN"] 0 false
  , mkBuildHeadVector 200 [hdr "X-Frame-Options" "SAMEORIGIN"] 0 true
  , mkBuildHeadVector 200 [hdr "Content-Security-Policy" "default-src 'self'"] 10 false
  , mkBuildHeadVector 200 [hdr "PERMISSIONS-POLICY" "geolocation=(self)"] 10 false
  , mkBuildHeadVector 200 [hdr "Referrer-Policy" "no-referrer"] 10 false
  , mkBuildHeadVector 200 [hdr "X-Content-Type-Options" "nosniff"] 10 false
  , mkBuildHeadVector 200 [hdr "Strict-Transport-Security" "max-age=31536000"] 10 false
  , mkBuildHeadVector 200 [hdr "Strict-Transport-Security" "max-age=31536000"] 10 true
  , mkBuildHeadVector 200
      [ hdr "strict-transport-security" "max-age=100"
      , hdr "permissions-policy" "camera=()"
      , hdr "referrer-policy" "no-referrer"
      , hdr "content-security-policy" "default-src 'self'"
      , hdr "x-frame-options" "SAMEORIGIN"
      , hdr "x-content-type-options" "nosniff"
      ] 88 false
  -- Header writability boundaries (token names, TAB, DEL, NUL, CR, LF, obs-text)
  , mkBuildHeadVector 200 [hdr "x-tab" "a\tb"] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-obs") [0xC3, 0xA9, 0x20, 0xFF]] 0 true
  , mkBuildHeadVector 200 [hdr "" "empty-name"] 0 true
  , mkBuildHeadVector 200 [hdr "x-bad: injected" "1"] 0 true
  , mkBuildHeadVector 200 [hdr "x bad" "1"] 0 true
  , mkBuildHeadVector 200 [hdr "x\tbad" "1"] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-nonascii-" ++ [0xC3, 0xA9]) (bytesOf "1")] 0 true
  , mkBuildHeadVector 200 [hdr "x-crlf" "one\r\nSet-Cookie: evil"] 0 true
  , mkBuildHeadVector 200 [hdr "x-lf" "one\nSet-Cookie: evil"] 0 true
  , mkBuildHeadVector 200 [hdr "x-cr" "one\rSet-Cookie: evil"] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-nul") [0x61, 0x00, 0x62]] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-soh") [0x01]] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-us") [0x1F]] 0 true
  , mkBuildHeadVector 200 [hdrBytes (bytesOf "x-del") [0x7F]] 0 true
  -- Suspected C3 bug case: unwritable security header in header_pairs suppresses stamping
  , mkBuildHeadVector 200 [hdr "x-frame-options" "DENY\r\nX-Injected: 1"] 0 false
  , mkBuildHeadVector 200 [hdr "strict-transport-security" "max-age=0\nEvil: 1"] 0 false
  -- Large bodyByteCount values
  , mkBuildHeadVector 200 [] 9 true
  , mkBuildHeadVector 200 [] 10 true
  , mkBuildHeadVector 200 [] 65536 false
  , mkBuildHeadVector 200 [] 2147483647 true
  , mkBuildHeadVector 200 [] 2147483648 true
  , mkBuildHeadVector 200 [] 9223372036854775807 false
  ]

def enumStatuses : List Int := [0, 200, 204, 418, 500, 600]
def enumBodyCounts : List Nat := [0, 42]
def enumDevFlags : List Bool := [false, true]

def enumSingleHeaders : List HeaderPair :=
  [ hdr "content-length" "999"
  , hdr "Content-Length" "0"
  , hdr "transfer-encoding" "chunked"
  , hdr "Transfer-Encoding" "gzip"
  , hdr "x-frame-options" "SAMEORIGIN"
  , hdr "X-Content-Type-Options" "nosniff"
  , hdr "strict-transport-security" "max-age=10"
  , hdr "content-type" "application/json"
  , hdr "x-bad:1" "v"
  , hdr "" "v"
  , hdr "x-crlf" "a\r\nb"
  , hdr "x-tab" "a\tb"
  ]

def enumBuildHeadSingles : List BuildHeadVector :=
  enumStatuses.flatMap fun st =>
    enumBodyCounts.flatMap fun bc =>
      enumDevFlags.flatMap fun dev =>
        enumSingleHeaders.map fun h =>
          mkBuildHeadVector st [h] bc dev

def enumPairLeftHeaders : List HeaderPair :=
  [ hdr "content-length" "123"
  , hdr "Transfer-Encoding" "chunked"
  , hdr "content-security-policy" "default-src 'self'"
  , hdr "x-request-id" "abc"
  ]

def enumPairRightHeaders : List HeaderPair :=
  [ hdr "strict-transport-security" "max-age=60"
  , hdr "x-frame-options" "SAMEORIGIN"
  , hdr "x-bad" "bad\r\n"
  , hdr "vary" "Accept-Encoding"
  ]

def enumBuildHeadPairs : List BuildHeadVector :=
  [200, 404, 418].flatMap fun st =>
    enumDevFlags.flatMap fun dev =>
      enumPairLeftHeaders.flatMap fun h1 =>
        enumPairRightHeaders.map fun h2 =>
          mkBuildHeadVector st [h1, h2] 7 dev

def buildHeadVectors : List BuildHeadVector :=
  curatedBuildHeadVectors ++ enumBuildHeadSingles ++ enumBuildHeadPairs

/-! ## 5. Generated C3 Conformance Test -/

private def emitHeaderStruct (h : HeaderPair) : String :=
  "{ .name = " ++ c3Bytes h.name ++ ", .value = " ++ c3Bytes h.value ++ " }"

private def emitStatusVectorEntry (v : StatusVector) : String :=
  "\t{ .raw_status = " ++ c3Long v.rawStatus ++
  ", .expected_sendable_status = " ++ c3Long v.expectedSendable ++
  ", .expected_prebuilt_line = " ++ c3Bytes v.expectedPrebuilt ++ " }"

private structure PooledHeaderState where
  pool : List HeaderPair
  entries : List String

private def collectPooledHeaders (vs : List BuildHeadVector) : PooledHeaderState :=
  vs.foldl
    (fun st v =>
      let off := st.pool.length
      let len := v.headers.length
      let entry :=
        "\t{ .status = " ++ c3Long v.status ++
        ", .header_offset = " ++ toString off ++
        ", .header_len = " ++ toString len ++
        ", .body_byte_count = " ++ c3Long (Int.ofNat v.bodyByteCount) ++
        ", .is_development = " ++ c3Bool v.isDevelopment ++
        ", .expected_head = " ++ c3Bytes v.expectedHead ++ " }"
      { pool := st.pool ++ v.headers, entries := st.entries ++ [entry] })
    { pool := [], entries := [] }

def generatedC3Source : String :=
  let statusCount := statusVectors.length
  let pooled := collectPooledHeaders buildHeadVectors
  let headerPoolCount := pooled.pool.length
  let headCount := buildHeadVectors.length
  let statusLines := String.intercalate ",\n" (statusVectors.map emitStatusVectorEntry)
  let headerLines := String.intercalate ",\n" (pooled.pool.map (fun h => "\t" ++ emitHeaderStruct h))
  let headLines := String.intercalate ",\n" pooled.entries
  String.intercalate "\n"
    [ "module foundation::http;"
    , ""
    , "import std::core::dstring;"
    , "import std::core::string;"
    , "import std::net;"
    , "import std::net::tcp;"
    , ""
    , "struct LeanResponseHeadStatusVector"
    , "{"
    , "\tlong raw_status;"
    , "\tlong expected_sendable_status;"
    , "\tString expected_prebuilt_line;"
    , "}"
    , ""
    , "struct LeanResponseHeadHeader"
    , "{"
    , "\tString name;"
    , "\tString value;"
    , "}"
    , ""
    , "struct LeanResponseHeadBuildVector"
    , "{"
    , "\tlong status;"
    , "\tsz header_offset;"
    , "\tsz header_len;"
    , "\tlong body_byte_count;"
    , "\tbool is_development;"
    , "\tString expected_head;"
    , "}"
    , ""
    , "const LeanResponseHeadStatusVector[" ++ toString statusCount ++ "] LEAN_RESPONSE_HEAD_STATUS_VECTORS = {"
    , statusLines
    , "};"
    , ""
    , "const LeanResponseHeadHeader[" ++ toString headerPoolCount ++ "] LEAN_RESPONSE_HEAD_HEADER_POOL = {"
    , headerLines
    , "};"
    , ""
    , "const LeanResponseHeadBuildVector[" ++ toString headCount ++ "] LEAN_RESPONSE_HEAD_VECTORS = {"
    , headLines
    , "};"
    , ""
    , "fn void lean_responsehead_status_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_RESPONSE_HEAD_STATUS_VECTORS)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tint actual_sendable = get_the_sendable_status((int)vector.raw_status);"
    , "\t\t\tassert("
    , "\t\t\t\tactual_sendable == (int)vector.expected_sendable_status,"
    , "\t\t\t\t\"response head status vector %d\", vector_index"
    , "\t\t\t);"
    , "\t\t\tString actual_prebuilt = get_the_prebuilt_status_line((int)vector.raw_status);"
    , "\t\t\tassert("
    , "\t\t\t\tactual_prebuilt == vector.expected_prebuilt_line,"
    , "\t\t\t\t\"response head prebuilt line vector %d\", vector_index"
    , "\t\t\t);"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    , "fn void lean_responsehead_build_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_RESPONSE_HEAD_VECTORS)"
    , "\t{"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tHttpResponse* response = create_the_response();"
    , "\t\t\tresponse.status = (int)vector.status;"
    , "\t\t\tif (vector.header_len > 0)"
    , "\t\t\t{"
    , "\t\t\t\tforeach (header : LEAN_RESPONSE_HEAD_HEADER_POOL[vector.header_offset : vector.header_len])"
    , "\t\t\t\t{"
    , "\t\t\t\t\tresponse.header_pairs.push({"
    , "\t\t\t\t\t\t.name = header.name,"
    , "\t\t\t\t\t\t.header_value = header.value,"
    , "\t\t\t\t\t});"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t\tDString head_buffer = dstring::temp();"
    , "\t\t\tbuild_the_response_head_into_the_buffer("
    , "\t\t\t\t&head_buffer,"
    , "\t\t\t\tresponse,"
    , "\t\t\t\t(sz)vector.body_byte_count,"
    , "\t\t\t\tvector.is_development"
    , "\t\t\t);"
    , "\t\t\tassert("
    , "\t\t\t\thead_buffer.str_view() == vector.expected_head,"
    , "\t\t\t\t\"response head build vector %d\", vector_index"
    , "\t\t\t);"
    , "\t\t\tassert("
    , "\t\t\t\tbuild_the_response_head(response, (sz)vector.body_byte_count, vector.is_development) == vector.expected_head,"
    , "\t\t\t\t\"response head wrapper vector %d\", vector_index"
    , "\t\t\t);"
    , "\t\t\tdispose_the_response(response);"
    , "\t\t};"
    , "\t}"
    , "}"
    , ""
    , "fn bool lean_responsehead_open_loopback_pair(TcpSocket* out_server, TcpSocket* out_client)"
    , "{"
    , "\tTcpServerSocket listener;"
    , "\tif (try opened = tcp::listen(\"127.0.0.1\", 0, 4, SocketOption.REUSEADDR))"
    , "\t{"
    , "\t\tlistener = opened;"
    , "\t}"
    , "\telse"
    , "\t{"
    , "\t\treturn false;"
    , "\t}"
    , "\tushort port = 0;"
    , "\tif (try bound = listener.local_port())"
    , "\t{"
    , "\t\tport = bound;"
    , "\t}"
    , "\telse"
    , "\t{"
    , "\t\t(void)listener.close();"
    , "\t\treturn false;"
    , "\t}"
    , "\tTcpSocket client;"
    , "\tif (try connected = tcp::connect(\"127.0.0.1\", (int)port))"
    , "\t{"
    , "\t\tclient = connected;"
    , "\t}"
    , "\telse"
    , "\t{"
    , "\t\t(void)listener.close();"
    , "\t\treturn false;"
    , "\t}"
    , "\tTcpSocket server;"
    , "\tif (try accepted = tcp::accept(&listener))"
    , "\t{"
    , "\t\tserver = accepted;"
    , "\t}"
    , "\telse"
    , "\t{"
    , "\t\t(void)client.close();"
    , "\t\t(void)listener.close();"
    , "\t\treturn false;"
    , "\t}"
    , "\t(void)listener.close();"
    , "\t*out_server = server;"
    , "\t*out_client = client;"
    , "\treturn true;"
    , "}"
    , ""
    , "fn void lean_responsehead_write_and_send_conformance() @test"
    , "{"
    , "\tforeach (vector_index, vector : LEAN_RESPONSE_HEAD_VECTORS)"
    , "\t{"
    , "\t\tif (vector.body_byte_count > 64)"
    , "\t\t{"
    , "\t\t\tcontinue;"
    , "\t\t}"
    , "\t\t@pool()"
    , "\t\t{"
    , "\t\t\tHttpResponse* response = create_the_response();"
    , "\t\t\tdefer dispose_the_response(response);"
    , "\t\t\tString body = \"\";"
    , "\t\t\tif (vector.body_byte_count > 0)"
    , "\t\t\t{"
    , "\t\t\t\tDString bbuf = dstring::temp();"
    , "\t\t\t\tfor (sz k = 0; k < (sz)vector.body_byte_count; k++)"
    , "\t\t\t\t{"
    , "\t\t\t\t\tbbuf.append_char('x');"
    , "\t\t\t\t}"
    , "\t\t\t\tbody = bbuf.str_view();"
    , "\t\t\t}"
    , "\t\t\twrite_the_buffer_body_to_the_response(response, (int)vector.status, body);"
    , "\t\t\tbool expected_unwritable = false;"
    , "\t\t\tif (vector.header_len > 0)"
    , "\t\t\t{"
    , "\t\t\t\tforeach (header : LEAN_RESPONSE_HEAD_HEADER_POOL[vector.header_offset : vector.header_len])"
    , "\t\t\t\t{"
    , "\t\t\t\t\tif (!check_if_the_header_is_writable(header.name, header.value))"
    , "\t\t\t\t\t{"
    , "\t\t\t\t\t\texpected_unwritable = true;"
    , "\t\t\t\t\t}"
    , "\t\t\t\t\twrite_the_header_to_the_response(response, header.name, header.value);"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t\tassert(response.has_unwritable_header == expected_unwritable, \"latch mismatch vector %d\", vector_index);"
    , "\t\t\tTcpSocket server_side;"
    , "\t\t\tTcpSocket client_side;"
    , "\t\t\tassert(lean_responsehead_open_loopback_pair(&server_side, &client_side), \"loopback open vector %d\", vector_index);"
    , "\t\t\tDString head_buffer = dstring::temp();"
    , "\t\t\tbool sent = send_the_response_to_the_client_with_head_buffer(response, &server_side, vector.is_development, &head_buffer);"
    , "\t\t\tassert(sent, \"send succeeded vector %d\", vector_index);"
    , "\t\t\t(void)server_side.close();"
    , "\t\t\tDString wire = dstring::temp();"
    , "\t\t\tchar[4096] scratch;"
    , "\t\t\twhile (true)"
    , "\t\t\t{"
    , "\t\t\t\tif (try n = client_side.read(scratch[..]))"
    , "\t\t\t\t{"
    , "\t\t\t\t\tif (n == 0)"
    , "\t\t\t\t\t{"
    , "\t\t\t\t\t\tbreak;"
    , "\t\t\t\t\t}"
    , "\t\t\t\t\twire.append_bytes(scratch[:n]);"
    , "\t\t\t\t}"
    , "\t\t\t\telse"
    , "\t\t\t\t{"
    , "\t\t\t\t\tbreak;"
    , "\t\t\t\t}"
    , "\t\t\t}"
    , "\t\t\t(void)client_side.close();"
    , "\t\t\tif (expected_unwritable)"
    , "\t\t\t{"
    , "\t\t\t\tassert(wire.str_view() == RESPONSE_REFUSAL_HEAD_TEXT, \"unwritable refusal wire vector %d\", vector_index);"
    , "\t\t\t}"
    , "\t\t\telse"
    , "\t\t\t{"
    , "\t\t\t\tString expected_wire = string::tformat(\"%s%s\", vector.expected_head, body);"
    , "\t\t\t\tassert(wire.str_view() == expected_wire, \"clean send wire vector %d\", vector_index);"
    , "\t\t\t}"
    , "\t\t};"
    , "\t}"
    , "}"
    ]

def generated : List (String × String) :=
  [("lean_responsehead_conformance_test.c3", generatedC3Source)]

end HttpServerSpec.ResponseHead
