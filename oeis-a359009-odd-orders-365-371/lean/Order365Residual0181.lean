import Order365Join

namespace GeneralOddShell.Order365
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses181 : List (Resid 181) := [⟨181,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover181 : witnesses181.map Resid.key=admitted 181 := by decide +kernel
def witnesses182 : List (Resid 182) := [⟨182,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover182 : witnesses182.map Resid.key=admitted 182 := by decide +kernel

end GeneralOddShell.Order365
