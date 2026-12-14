import Order269Join

namespace GeneralOddShell.Order269
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses133 : List (Resid 133) := [⟨133,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover133 : witnesses133.map Resid.key=admitted 133 := by decide +kernel
def witnesses134 : List (Resid 134) := [⟨134,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover134 : witnesses134.map Resid.key=admitted 134 := by decide +kernel

end GeneralOddShell.Order269
