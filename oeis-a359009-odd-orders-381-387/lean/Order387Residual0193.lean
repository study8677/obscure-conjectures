import Order387Join

namespace GeneralOddShell.Order387
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses193 : List (Resid 193) := [⟨193,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover193 : witnesses193.map Resid.key=admitted 193 := by decide +kernel

end GeneralOddShell.Order387
