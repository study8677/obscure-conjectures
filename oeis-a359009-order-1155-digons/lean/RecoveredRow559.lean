import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts559 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals559 : List Residual := []
theorem residualCheck559 : rowCandidates 559 cuts559=residuals559 := by decide +kernel
def certified559 : PackedRow := ⟨559,cuts559,residuals559,residualCheck559⟩
end Recovery1155
