import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts572 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals572 : List Residual := []
theorem residualCheck572 : rowCandidates 572 cuts572=residuals572 := by decide +kernel
def certified572 : PackedRow := ⟨572,cuts572,residuals572,residualCheck572⟩
end Recovery1155
