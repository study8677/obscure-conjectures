import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts563 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals563 : List Residual := []
theorem residualCheck563 : rowCandidates 563 cuts563=residuals563 := by decide +kernel
def certified563 : PackedRow := ⟨563,cuts563,residuals563,residualCheck563⟩
end Recovery1155
