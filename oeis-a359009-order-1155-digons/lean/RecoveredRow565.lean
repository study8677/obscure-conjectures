import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts565 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578)
]
def residuals565 : List Residual := []
theorem residualCheck565 : rowCandidates 565 cuts565=residuals565 := by decide +kernel
def certified565 : PackedRow := ⟨565,cuts565,residuals565,residualCheck565⟩
end Recovery1155
