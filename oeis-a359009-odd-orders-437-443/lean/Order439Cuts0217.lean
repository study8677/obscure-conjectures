import QuarterGapClosure
import Order439RowZip

namespace GeneralOddShell.Order439
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass217 : (List.range' 217 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,220,220),(0,0,220,220)]
theorem pass218 : (List.range' 218 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 218 e)
  · rfl
  · decide +kernel
def row219 : Array Cut := #[(0,1,220,220)]
theorem pass219 : (List.range' 219 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 219 e row219[e-219]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row219 219 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 219 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order439
