import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts566 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals566 : List Residual := []
theorem residualCheck566 : rowCandidates 566 cuts566=residuals566 := by decide +kernel
def certified566 : PackedRow := ⟨566,cuts566,residuals566,residualCheck566⟩
end Recovery1155
