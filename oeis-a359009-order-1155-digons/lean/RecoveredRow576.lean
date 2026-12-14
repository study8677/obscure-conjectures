import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts576 : List Cut := [
(0,1,578,578),(0,0,578,578)
]
def residuals576 : List Residual := []
theorem residualCheck576 : rowCandidates 576 cuts576=residuals576 := by decide +kernel
def certified576 : PackedRow := ⟨576,cuts576,residuals576,residualCheck576⟩
end Recovery1155
