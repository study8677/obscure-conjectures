import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts575 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals575 : List Residual := []
theorem residualCheck575 : rowCandidates 575 cuts575=residuals575 := by decide +kernel
def certified575 : PackedRow := ⟨575,cuts575,residuals575,residualCheck575⟩
end Recovery1155
