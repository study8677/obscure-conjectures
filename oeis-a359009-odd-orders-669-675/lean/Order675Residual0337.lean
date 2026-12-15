import Order675Join

namespace GeneralOddShell.Order675
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses337 : List (Resid 337) := [⟨337,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover337 : witnesses337.map Resid.key=admitted 337 := by decide +kernel

end GeneralOddShell.Order675
