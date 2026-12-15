import QuarterGapClosure
import Order681RowZip

namespace GeneralOddShell.Order681
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass337 : (List.range' 337 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 337 e)
  · rfl
  · decide +kernel
def row338 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass338 : (List.range' 338 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 338 e row338[e-338]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row338 338 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 338 e)
  · rfl
  · decide +kernel
def row339 : Array Cut := #[(0,1,341,341),(0,0,341,341)]
theorem pass339 : (List.range' 339 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 339 e row339[e-339]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row339 339 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 339 e)
  · rfl
  · decide +kernel
def row340 : Array Cut := #[(0,1,341,341)]
theorem pass340 : (List.range' 340 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 340 e row340[e-340]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row340 340 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 340 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order681
