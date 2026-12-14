import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts561 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals561 : List Residual := []
theorem residualCheck561 : rowCandidates 561 cuts561=residuals561 := by decide +kernel
def certified561 : PackedRow := ⟨561,cuts561,residuals561,residualCheck561⟩
end Recovery1155
