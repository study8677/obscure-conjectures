import Order411Join

namespace GeneralOddShell.Order411
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses205 : List (Resid 205) := [⟨205,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover205 : witnesses205.map Resid.key=admitted 205 := by decide +kernel

end GeneralOddShell.Order411
