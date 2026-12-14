import Order435Join

namespace GeneralOddShell.Order435
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses217 : List (Resid 217) := [⟨217,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover217 : witnesses217.map Resid.key=admitted 217 := by decide +kernel

end GeneralOddShell.Order435
