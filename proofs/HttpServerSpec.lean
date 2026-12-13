import HttpServerSpec.Emit
import HttpServerSpec.Tokens
import HttpServerSpec.Numbers
import HttpServerSpec.RequestHead
import HttpServerSpec.TargetAndRoute
import HttpServerSpec.StaticPaths
import HttpServerSpec.Addresses
import HttpServerSpec.RateWindow
import HttpServerSpec.ResponseHead
import HttpServerSpec.Negotiation

namespace HttpServerSpec

def allGenerated : List (String × String) :=
  Tokens.generated ++
  Numbers.generated ++
  RequestHead.generated ++
  TargetAndRoute.generated ++
  StaticPaths.generated ++
  Addresses.generated ++
  RateWindow.generated ++
  ResponseHead.generated ++
  Negotiation.generated

end HttpServerSpec
