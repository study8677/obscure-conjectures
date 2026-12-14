import QuarterGapClosure
import Order417RowZip

namespace GeneralOddShell.Order417
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass205 : (List.range' 205 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 205 e)
  · rfl
  · decide +kernel
def row206 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass206 : (List.range' 206 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 206 e row206[e-206]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row206 206 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 206 e)
  · rfl
  · decide +kernel
def row207 : Array Cut := #[(0,1,209,209),(0,0,209,209)]
theorem pass207 : (List.range' 207 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 207 e row207[e-207]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row207 207 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 207 e)
  · rfl
  · decide +kernel
def row208 : Array Cut := #[(0,1,209,209)]
theorem pass208 : (List.range' 208 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 208 e row208[e-208]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row208 208 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 208 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order417
