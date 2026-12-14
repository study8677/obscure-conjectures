import QuarterGapClosure
import Order477RowZip

namespace GeneralOddShell.Order477
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,239,239),(0,0,239,239),(0,0,239,239),(0,0,239,239)]
theorem pass235 : (List.range' 235 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,239,239),(0,0,239,239),(0,0,239,239)]
theorem pass236 : (List.range' 236 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S fastBox 236 e)
  · rfl
  · decide +kernel
def row237 : Array Cut := #[(0,1,239,239),(0,0,239,239)]
theorem pass237 : (List.range' 237 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S boxAt 237 e row237[e-237]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row237 237 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S fastBox 237 e)
  · rfl
  · decide +kernel
def row238 : Array Cut := #[(0,1,239,239)]
theorem pass238 : (List.range' 238 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S boxAt 238 e row238[e-238]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row238 238 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 477 S fastBox 238 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order477
