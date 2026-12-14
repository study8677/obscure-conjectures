import QuarterGapClosure
import Order415RowZip

namespace GeneralOddShell.Order415
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass205 : (List.range' 205 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 205 e)
  · rfl
  · decide +kernel
def row206 : Array Cut := #[(0,1,208,208),(0,0,208,208)]
theorem pass206 : (List.range' 206 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 206 e row206[e-206]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row206 206 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 206 e)
  · rfl
  · decide +kernel
def row207 : Array Cut := #[(0,1,208,208)]
theorem pass207 : (List.range' 207 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 207 e row207[e-207]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row207 207 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 207 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order415
