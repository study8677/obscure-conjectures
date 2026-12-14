import QuarterGapClosure
import Order479RowZip

namespace GeneralOddShell.Order479
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass235 : (List.range' 235 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass236 : (List.range' 236 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 236 e)
  · rfl
  · decide +kernel
def row237 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass237 : (List.range' 237 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 237 e row237[e-237]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row237 237 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 237 e)
  · rfl
  · decide +kernel
def row238 : Array Cut := #[(0,1,240,240),(0,0,240,240)]
theorem pass238 : (List.range' 238 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 238 e row238[e-238]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row238 238 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 238 e)
  · rfl
  · decide +kernel
def row239 : Array Cut := #[(0,1,240,240)]
theorem pass239 : (List.range' 239 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 239 e row239[e-239]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row239 239 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 239 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order479
