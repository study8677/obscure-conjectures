import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts574 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals574 : List Residual := []
theorem residualCheck574 : rowCandidates 574 cuts574=residuals574 := by decide +kernel
def certified574 : PackedRow := ⟨574,cuts574,residuals574,residualCheck574⟩
end Recovery1155
