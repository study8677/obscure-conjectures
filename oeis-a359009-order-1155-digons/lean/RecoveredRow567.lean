import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts567 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals567 : List Residual := []
theorem residualCheck567 : rowCandidates 567 cuts567=residuals567 := by decide +kernel
def certified567 : PackedRow := ⟨567,cuts567,residuals567,residualCheck567⟩
end Recovery1155
