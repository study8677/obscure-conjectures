import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts577 : List Cut := [
(0,1,578,578)
]
def residuals577 : List Residual := []
theorem residualCheck577 : rowCandidates 577 cuts577=residuals577 := by decide +kernel
def certified577 : PackedRow := ⟨577,cuts577,residuals577,residualCheck577⟩
end Recovery1155
