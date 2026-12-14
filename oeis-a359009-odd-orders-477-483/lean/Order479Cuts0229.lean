import QuarterGapClosure
import Order479RowZip

namespace GeneralOddShell.Order479
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row229 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass229 : (List.range' 229 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 229 e row229[e-229]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row229 229 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 229 e)
  · rfl
  · decide +kernel
def row230 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass230 : (List.range' 230 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 230 e row230[e-230]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row230 230 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 230 e)
  · rfl
  · decide +kernel
def row231 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass231 : (List.range' 231 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 231 e row231[e-231]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row231 231 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 231 e)
  · rfl
  · decide +kernel
def row232 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass232 : (List.range' 232 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 232 e row232[e-232]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row232 232 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 232 e)
  · rfl
  · decide +kernel
def row233 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass233 : (List.range' 233 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 233 e row233[e-233]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row233 233 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 233 e)
  · rfl
  · decide +kernel
def row234 : Array Cut := #[(0,1,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240),(0,0,240,240)]
theorem pass234 : (List.range' 234 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S boxAt 234 e row234[e-234]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row234 234 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 479 S fastBox 234 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order479
