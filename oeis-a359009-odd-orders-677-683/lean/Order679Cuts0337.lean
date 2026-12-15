import QuarterGapClosure
import Order679RowZip

namespace GeneralOddShell.Order679
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass337 : (List.range' 337 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 337 e)
  · rfl
  · decide +kernel
def row338 : Array Cut := #[(0,1,340,340),(0,0,340,340)]
theorem pass338 : (List.range' 338 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 338 e row338[e-338]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row338 338 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 338 e)
  · rfl
  · decide +kernel
def row339 : Array Cut := #[(0,1,340,340)]
theorem pass339 : (List.range' 339 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 339 e row339[e-339]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row339 339 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 339 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order679
