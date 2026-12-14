import QuarterGapClosure
import Order441RowZip

namespace GeneralOddShell.Order441
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,221,221),(0,0,221,221),(0,0,221,221),(0,0,221,221)]
theorem pass217 : (List.range' 217 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,221,221),(0,0,221,221),(0,0,221,221)]
theorem pass218 : (List.range' 218 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S fastBox 218 e)
  · rfl
  · decide +kernel
def row219 : Array Cut := #[(0,1,221,221),(0,0,221,221)]
theorem pass219 : (List.range' 219 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S boxAt 219 e row219[e-219]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row219 219 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S fastBox 219 e)
  · rfl
  · decide +kernel
def row220 : Array Cut := #[(0,1,221,221)]
theorem pass220 : (List.range' 220 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S boxAt 220 e row220[e-220]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row220 220 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 441 S fastBox 220 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order441
