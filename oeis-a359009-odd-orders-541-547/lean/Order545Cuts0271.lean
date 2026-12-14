import QuarterGapClosure
import Order545RowZip

namespace GeneralOddShell.Order545
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row271 : Array Cut := #[(0,1,273,273),(0,0,273,273)]
theorem pass271 : (List.range' 271 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 271 e row271[e-271]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row271 271 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 271 e)
  · rfl
  · decide +kernel
def row272 : Array Cut := #[(0,1,273,273)]
theorem pass272 : (List.range' 272 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 272 e row272[e-272]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row272 272 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 272 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order545
