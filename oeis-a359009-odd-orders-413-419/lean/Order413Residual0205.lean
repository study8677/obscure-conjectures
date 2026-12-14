import Order413Join

namespace GeneralOddShell.Order413
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses205 : List (Resid 205) := [⟨205,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover205 : witnesses205.map Resid.key=admitted 205 := by decide +kernel
def witnesses206 : List (Resid 206) := [⟨206,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover206 : witnesses206.map Resid.key=admitted 206 := by decide +kernel

end GeneralOddShell.Order413
