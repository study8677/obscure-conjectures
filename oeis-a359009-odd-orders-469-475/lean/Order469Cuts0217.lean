import QuarterGapClosure
import Order469RowZip

namespace GeneralOddShell.Order469
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass217 : (List.range' 217 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass218 : (List.range' 218 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 218 e)
  · rfl
  · decide +kernel
def row219 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass219 : (List.range' 219 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 219 e row219[e-219]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row219 219 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 219 e)
  · rfl
  · decide +kernel
def row220 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass220 : (List.range' 220 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 220 e row220[e-220]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row220 220 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 220 e)
  · rfl
  · decide +kernel
def row221 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass221 : (List.range' 221 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 221 e row221[e-221]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row221 221 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 221 e)
  · rfl
  · decide +kernel
def row222 : Array Cut := #[(0,1,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235),(0,0,235,235)]
theorem pass222 : (List.range' 222 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S boxAt 222 e row222[e-222]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row222 222 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 469 S fastBox 222 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order469
