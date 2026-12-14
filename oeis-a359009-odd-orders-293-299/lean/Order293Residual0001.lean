import Order293Join

namespace GeneralOddShell.Order293
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def witnesses1 : List (Resid 1) := [⟨1,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨1,1,ResidualCertificate.gridLeft (⟨⟨0,1,1,2⟩,false,false,147,0⟩ : GridRow 293) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover1 : witnesses1.map Resid.key=admitted 1 := by decide +kernel
def witnesses2 : List (Resid 2) := [⟨2,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover2 : witnesses2.map Resid.key=admitted 2 := by decide +kernel
def witnesses3 : List (Resid 3) := [⟨3,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover3 : witnesses3.map Resid.key=admitted 3 := by decide +kernel
def witnesses4 : List (Resid 4) := [⟨4,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover4 : witnesses4.map Resid.key=admitted 4 := by decide +kernel
def witnesses5 : List (Resid 5) := [⟨5,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover5 : witnesses5.map Resid.key=admitted 5 := by decide +kernel
def witnesses6 : List (Resid 6) := [⟨6,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover6 : witnesses6.map Resid.key=admitted 6 := by decide +kernel
def witnesses7 : List (Resid 7) := [⟨7,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover7 : witnesses7.map Resid.key=admitted 7 := by decide +kernel
def witnesses8 : List (Resid 8) := [⟨8,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨138,129,ResidualCertificate.gridLeft (⟨⟨0,8,64,202⟩,false,false,218,0⟩ : GridRow 293) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover8 : witnesses8.map Resid.key=admitted 8 := by decide +kernel
def witnesses9 : List (Resid 9) := [⟨9,0,ResidualCertificate.identical (by decide +kernel)⟩]
theorem cover9 : witnesses9.map Resid.key=admitted 9 := by decide +kernel
def witnesses10 : List (Resid 10) := [⟨10,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨121,80,ResidualCertificate.gridLeft (⟨⟨0,10,25,146⟩,false,false,208,0⟩ : GridRow 293) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover10 : witnesses10.map Resid.key=admitted 10 := by decide +kernel
def witnesses11 : List (Resid 11) := [⟨11,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨134,120,ResidualCertificate.gridLeft (⟨⟨0,11,59,193⟩,false,false,217,0⟩ : GridRow 293) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover11 : witnesses11.map Resid.key=admitted 11 := by decide +kernel
def witnesses12 : List (Resid 12) := [⟨12,0,ResidualCertificate.identical (by decide +kernel)⟩,
⟨125,36,ResidualCertificate.third (⟨⟨0,12,105,273⟩,1,53⟩ : ThirdRow 293) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩]
theorem cover12 : witnesses12.map Resid.key=admitted 12 := by decide +kernel

end GeneralOddShell.Order293
