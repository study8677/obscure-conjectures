import Order255Join

namespace GeneralOddShell.Order255
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses25 : List (Resid 25) := [⟨25,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover25 : witnesses25.map Resid.key=admitted 25 := by decide +kernel
def witnesses26 : List (Resid 26) := [⟨26,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover26 : witnesses26.map Resid.key=admitted 26 := by decide +kernel
def witnesses27 : List (Resid 27) := [⟨27,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨80,69,ResidualCertificate.third (⟨⟨0,27,43,123⟩,2,176⟩ : ThirdRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover27 : witnesses27.map Resid.key=admitted 27 := by decide +kernel
def witnesses28 : List (Resid 28) := [⟨28,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover28 : witnesses28.map Resid.key=admitted 28 := by decide +kernel
def witnesses29 : List (Resid 29) := [⟨29,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨54,10,ResidualCertificate.gridLeft (⟨⟨0,29,52,253⟩,false,true,0,186⟩ : GridRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover29 : witnesses29.map Resid.key=admitted 29 := by decide +kernel
def witnesses30 : List (Resid 30) := [⟨30,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover30 : witnesses30.map Resid.key=admitted 30 := by decide +kernel
def witnesses31 : List (Resid 31) := [⟨31,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨79,74,ResidualCertificate.gridLeft (⟨⟨0,31,50,129⟩,false,false,172,0⟩ : GridRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover31 : witnesses31.map Resid.key=admitted 31 := by decide +kernel
def witnesses32 : List (Resid 32) := [⟨32,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover32 : witnesses32.map Resid.key=admitted 32 := by decide +kernel
def witnesses33 : List (Resid 33) := [⟨33,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover33 : witnesses33.map Resid.key=admitted 33 := by decide +kernel
def witnesses34 : List (Resid 34) := [⟨34,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover34 : witnesses34.map Resid.key=admitted 34 := by decide +kernel
def witnesses35 : List (Resid 35) := [⟨35,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨41,43,ResidualCertificate.gridLeft (⟨⟨0,35,40,81⟩,false,false,150,0⟩ : GridRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
⟨49,49,ResidualCertificate.gridLeft (⟨⟨0,35,42,91⟩,false,false,155,0⟩ : GridRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
⟨68,11,ResidualCertificate.gridLeft (⟨⟨0,35,63,250⟩,false,false,0,39⟩ : GridRow 255) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover35 : witnesses35.map Resid.key=admitted 35 := by decide +kernel
def witnesses36 : List (Resid 36) := [⟨36,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover36 : witnesses36.map Resid.key=admitted 36 := by decide +kernel

end GeneralOddShell.Order255
