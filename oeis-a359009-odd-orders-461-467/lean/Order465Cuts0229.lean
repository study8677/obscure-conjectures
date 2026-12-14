import QuarterGapClosure
import Order465RowZip

namespace GeneralOddShell.Order465
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row229 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass229 : (List.range' 229 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 229 e row229[e-229]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row229 229 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 229 e)
  · rfl
  · decide +kernel
def row230 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass230 : (List.range' 230 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 230 e row230[e-230]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row230 230 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 230 e)
  · rfl
  · decide +kernel
def row231 : Array Cut := #[(0,1,233,233),(0,0,233,233)]
theorem pass231 : (List.range' 231 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 231 e row231[e-231]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row231 231 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 231 e)
  · rfl
  · decide +kernel
def row232 : Array Cut := #[(0,1,233,233)]
theorem pass232 : (List.range' 232 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 232 e row232[e-232]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row232 232 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 232 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order465
