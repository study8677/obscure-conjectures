import Order325Join

namespace GeneralOddShell.Order325
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses1 : List (Resid 1) := [⟨1,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨1,1,ResidualCertificate.gridLeft (⟨⟨0,1,1,2⟩,false,false,163,0⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover1 : witnesses1.map Resid.key=admitted 1 := by decide +kernel
def witnesses2 : List (Resid 2) := [⟨2,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover2 : witnesses2.map Resid.key=admitted 2 := by decide +kernel
def witnesses3 : List (Resid 3) := [⟨3,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover3 : witnesses3.map Resid.key=admitted 3 := by decide +kernel
def witnesses4 : List (Resid 4) := [⟨4,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover4 : witnesses4.map Resid.key=admitted 4 := by decide +kernel
def witnesses5 : List (Resid 5) := [⟨5,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover5 : witnesses5.map Resid.key=admitted 5 := by decide +kernel
def witnesses6 : List (Resid 6) := [⟨6,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨77,34,ResidualCertificate.gridLeft (⟨⟨0,6,76,324⟩,false,false,0,39⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover6 : witnesses6.map Resid.key=admitted 6 := by decide +kernel
def witnesses7 : List (Resid 7) := [⟨7,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover7 : witnesses7.map Resid.key=admitted 7 := by decide +kernel
def witnesses8 : List (Resid 8) := [⟨8,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨152,33,ResidualCertificate.gridLeft (⟨⟨0,8,113,286⟩,false,false,0,78⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
⟨153,130,ResidualCertificate.gridLeft (⟨⟨0,8,58,211⟩,false,false,241,0⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover8 : witnesses8.map Resid.key=admitted 8 := by decide +kernel
def witnesses9 : List (Resid 9) := [⟨9,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover9 : witnesses9.map Resid.key=admitted 9 := by decide +kernel
def witnesses10 : List (Resid 10) := [⟨10,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover10 : witnesses10.map Resid.key=admitted 10 := by decide +kernel
def witnesses11 : List (Resid 11) := [⟨11,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨137,93,ResidualCertificate.gridLeft (⟨⟨0,11,30,167⟩,false,false,232,0⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
⟨149,28,ResidualCertificate.gridLeft (⟨⟨0,11,108,284⟩,false,false,0,77⟩ : GridRow 325) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover11 : witnesses11.map Resid.key=admitted 11 := by decide +kernel
def witnesses12 : List (Resid 12) := [⟨12,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover12 : witnesses12.map Resid.key=admitted 12 := by decide +kernel

end GeneralOddShell.Order325
