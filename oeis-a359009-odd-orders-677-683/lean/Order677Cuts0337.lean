import QuarterGapClosure
import Order677RowZip

namespace GeneralOddShell.Order677
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,339,339),(0,0,339,339)]
theorem pass337 : (List.range' 337 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 677 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 677 S fastBox 337 e)
  · rfl
  · decide +kernel
def row338 : Array Cut := #[(0,1,339,339)]
theorem pass338 : (List.range' 338 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 677 S boxAt 338 e row338[e-338]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row338 338 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 677 S fastBox 338 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order677
