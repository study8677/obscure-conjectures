import QuarterGapClosure
import Order683RowZip

namespace GeneralOddShell.Order683
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,342,342),(0,0,342,342),(0,0,342,342),(0,0,342,342),(0,0,342,342)]
theorem pass337 : (List.range' 337 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S fastBox 337 e)
  · rfl
  · decide +kernel
def row338 : Array Cut := #[(0,1,342,342),(0,0,342,342),(0,0,342,342),(0,0,342,342)]
theorem pass338 : (List.range' 338 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S boxAt 338 e row338[e-338]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row338 338 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S fastBox 338 e)
  · rfl
  · decide +kernel
def row339 : Array Cut := #[(0,1,342,342),(0,0,342,342),(0,0,342,342)]
theorem pass339 : (List.range' 339 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S boxAt 339 e row339[e-339]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row339 339 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S fastBox 339 e)
  · rfl
  · decide +kernel
def row340 : Array Cut := #[(0,1,342,342),(0,0,342,342)]
theorem pass340 : (List.range' 340 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S boxAt 340 e row340[e-340]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row340 340 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S fastBox 340 e)
  · rfl
  · decide +kernel
def row341 : Array Cut := #[(0,1,342,342)]
theorem pass341 : (List.range' 341 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S boxAt 341 e row341[e-341]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row341 341 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 683 S fastBox 341 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order683
