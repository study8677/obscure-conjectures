import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts564 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578)
]
def residuals564 : List Residual := []
theorem residualCheck564 : rowCandidates 564 cuts564=residuals564 := by decide +kernel
def certified564 : PackedRow := ⟨564,cuts564,residuals564,residualCheck564⟩
end Recovery1155
