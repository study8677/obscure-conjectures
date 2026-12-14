import Order483Join

namespace GeneralOddShell.Order483
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses241 : List (Resid 241) := [⟨241,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover241 : witnesses241.map Resid.key=admitted 241 := by decide +kernel

end GeneralOddShell.Order483
