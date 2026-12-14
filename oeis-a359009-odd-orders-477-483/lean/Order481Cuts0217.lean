import QuarterGapClosure
import Order481RowZip

namespace GeneralOddShell.Order481
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass217 : (List.range' 217 24).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 24 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass218 : (List.range' 218 23).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 23 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 218 e)
  · rfl
  · decide +kernel
def row219 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass219 : (List.range' 219 22).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 219 e row219[e-219]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row219 219 22 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 219 e)
  · rfl
  · decide +kernel
def row220 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass220 : (List.range' 220 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 220 e row220[e-220]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row220 220 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 220 e)
  · rfl
  · decide +kernel
def row221 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass221 : (List.range' 221 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 221 e row221[e-221]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row221 221 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 221 e)
  · rfl
  · decide +kernel
def row222 : Array Cut := #[(0,1,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241),(0,0,241,241)]
theorem pass222 : (List.range' 222 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S boxAt 222 e row222[e-222]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row222 222 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 481 S fastBox 222 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order481
