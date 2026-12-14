import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts569 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals569 : List Residual := []
theorem residualCheck569 : rowCandidates 569 cuts569=residuals569 := by decide +kernel
def certified569 : PackedRow := ⟨569,cuts569,residuals569,residualCheck569⟩
end Recovery1155
