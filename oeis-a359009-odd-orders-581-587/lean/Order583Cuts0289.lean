import QuarterGapClosure
import Order583RowZip

namespace GeneralOddShell.Order583
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass289 : (List.range' 289 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 289 e)
  · rfl
  · decide +kernel
def row290 : Array Cut := #[(0,1,292,292),(0,0,292,292)]
theorem pass290 : (List.range' 290 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 290 e row290[e-290]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row290 290 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 290 e)
  · rfl
  · decide +kernel
def row291 : Array Cut := #[(0,1,292,292)]
theorem pass291 : (List.range' 291 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 291 e row291[e-291]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row291 291 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 291 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order583
