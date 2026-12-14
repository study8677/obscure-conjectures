import Order363Join

namespace GeneralOddShell.Order363
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses181 : List (Resid 181) := [⟨181,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover181 : witnesses181.map Resid.key=admitted 181 := by decide +kernel

end GeneralOddShell.Order363
