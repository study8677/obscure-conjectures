import QuarterGapClosure
import Order449RowZip

namespace GeneralOddShell.Order449
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass217 : (List.range' 217 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass218 : (List.range' 218 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 218 e)
  · rfl
  · decide +kernel
def row219 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass219 : (List.range' 219 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 219 e row219[e-219]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row219 219 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 219 e)
  · rfl
  · decide +kernel
def row220 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass220 : (List.range' 220 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 220 e row220[e-220]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row220 220 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 220 e)
  · rfl
  · decide +kernel
def row221 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass221 : (List.range' 221 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 221 e row221[e-221]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row221 221 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 221 e)
  · rfl
  · decide +kernel
def row222 : Array Cut := #[(0,1,225,225),(0,0,225,225),(0,0,225,225)]
theorem pass222 : (List.range' 222 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 222 e row222[e-222]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row222 222 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 222 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order449
