import QuarterGapClosure
import Order463RowZip

namespace GeneralOddShell.Order463
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row229 : Array Cut := #[(0,1,232,232),(0,0,232,232),(0,0,232,232)]
theorem pass229 : (List.range' 229 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S boxAt 229 e row229[e-229]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row229 229 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S fastBox 229 e)
  · rfl
  · decide +kernel
def row230 : Array Cut := #[(0,1,232,232),(0,0,232,232)]
theorem pass230 : (List.range' 230 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S boxAt 230 e row230[e-230]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row230 230 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S fastBox 230 e)
  · rfl
  · decide +kernel
def row231 : Array Cut := #[(0,1,232,232)]
theorem pass231 : (List.range' 231 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S boxAt 231 e row231[e-231]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row231 231 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 463 S fastBox 231 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order463
