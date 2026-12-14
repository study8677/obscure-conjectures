import Order245Join

namespace GeneralOddShell.Order245
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses121 : List (Resid 121) := [⟨121,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover121 : witnesses121.map Resid.key=admitted 121 := by decide +kernel
def witnesses122 : List (Resid 122) := [⟨122,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover122 : witnesses122.map Resid.key=admitted 122 := by decide +kernel

end GeneralOddShell.Order245
