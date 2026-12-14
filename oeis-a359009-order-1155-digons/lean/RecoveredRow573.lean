import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts573 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals573 : List Residual := []
theorem residualCheck573 : rowCandidates 573 cuts573=residuals573 := by decide +kernel
def certified573 : PackedRow := ⟨573,cuts573,residuals573,residualCheck573⟩
end Recovery1155
