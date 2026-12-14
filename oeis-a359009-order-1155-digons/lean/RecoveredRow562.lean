import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts562 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals562 : List Residual := []
theorem residualCheck562 : rowCandidates 562 cuts562=residuals562 := by decide +kernel
def certified562 : PackedRow := ⟨562,cuts562,residuals562,residualCheck562⟩
end Recovery1155
