import Order581Join

namespace GeneralOddShell.Order581
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses289 : List (Resid 289) := [⟨289,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover289 : witnesses289.map Resid.key=admitted 289 := by decide +kernel
def witnesses290 : List (Resid 290) := [⟨290,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover290 : witnesses290.map Resid.key=admitted 290 := by decide +kernel

end GeneralOddShell.Order581
