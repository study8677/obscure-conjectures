import Order485Join

namespace GeneralOddShell.Order485
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses241 : List (Resid 241) := [⟨241,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover241 : witnesses241.map Resid.key=admitted 241 := by decide +kernel
def witnesses242 : List (Resid 242) := [⟨242,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover242 : witnesses242.map Resid.key=admitted 242 := by decide +kernel

end GeneralOddShell.Order485
