import RecoveredRowBase
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cuts560 : List Cut := [
(0,1,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),
(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)
]
def residuals560 : List Residual := []
theorem residualCheck560 : rowCandidates 560 cuts560=residuals560 := by decide +kernel
def certified560 : PackedRow := ⟨560,cuts560,residuals560,residualCheck560⟩
end Recovery1155
