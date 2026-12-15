import Order651Join

namespace GeneralOddShell.Order651
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses325 : List (Resid 325) := [⟨325,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover325 : witnesses325.map Resid.key=admitted 325 := by decide +kernel

end GeneralOddShell.Order651
