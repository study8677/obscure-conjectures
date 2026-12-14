import Order291Join

namespace GeneralOddShell.Order291
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses145 : List (Resid 145) := [⟨145,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover145 : witnesses145.map Resid.key=admitted 145 := by decide +kernel

end GeneralOddShell.Order291
