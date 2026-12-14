import Order437Join

namespace GeneralOddShell.Order437
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses217 : List (Resid 217) := [⟨217,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover217 : witnesses217.map Resid.key=admitted 217 := by decide +kernel
def witnesses218 : List (Resid 218) := [⟨218,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover218 : witnesses218.map Resid.key=admitted 218 := by decide +kernel

end GeneralOddShell.Order437
