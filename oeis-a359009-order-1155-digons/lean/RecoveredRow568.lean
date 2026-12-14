import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts568 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals568 : List Residual := []
theorem residualCheck568 : rowCandidates 568 cuts568=residuals568 := by decide +kernel
def certified568 : PackedRow := ⟨568,cuts568,residuals568,residualCheck568⟩
end Recovery1155
