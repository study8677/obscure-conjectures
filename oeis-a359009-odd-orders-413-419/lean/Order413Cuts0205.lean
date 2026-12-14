import QuarterGapClosure
import Order413RowZip

namespace GeneralOddShell.Order413
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,207,207),(0,0,207,207)]
theorem pass205 : (List.range' 205 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 413 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 413 S fastBox 205 e)
  · rfl
  · decide +kernel
def row206 : Array Cut := #[(0,1,207,207)]
theorem pass206 : (List.range' 206 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 413 S boxAt 206 e row206[e-206]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row206 206 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 413 S fastBox 206 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order413
