import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts571 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals571 : List Residual := []
theorem residualCheck571 : rowCandidates 571 cuts571=residuals571 := by decide +kernel
def certified571 : PackedRow := ⟨571,cuts571,residuals571,residualCheck571⟩
end Recovery1155
