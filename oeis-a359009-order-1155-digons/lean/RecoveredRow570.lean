import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts570 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals570 : List Residual := []
theorem residualCheck570 : rowCandidates 570 cuts570=residuals570 := by decide +kernel
def certified570 : PackedRow := ⟨570,cuts570,residuals570,residualCheck570⟩
end Recovery1155
