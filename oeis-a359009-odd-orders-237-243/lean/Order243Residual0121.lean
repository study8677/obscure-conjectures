import Order243Join

namespace GeneralOddShell.Order243
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses121 : List (Resid 121) := [⟨121,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover121 : witnesses121.map Resid.key=admitted 121 := by decide +kernel

end GeneralOddShell.Order243
