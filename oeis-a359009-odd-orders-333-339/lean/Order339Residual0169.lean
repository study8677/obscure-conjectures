import Order339Join

namespace GeneralOddShell.Order339
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses169 : List (Resid 169) := [⟨169,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover169 : witnesses169.map Resid.key=admitted 169 := by decide +kernel

end GeneralOddShell.Order339
