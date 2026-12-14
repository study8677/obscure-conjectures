import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts554 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals554 : List Residual := []
theorem residualCheck554 : rowCandidates 554 cuts554=residuals554 := by decide +kernel
def certified554 : PackedRow := ⟨554,cuts554,residuals554,residualCheck554⟩
end Recovery1155
