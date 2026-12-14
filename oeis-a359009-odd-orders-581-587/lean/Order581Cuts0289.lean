import QuarterGapClosure
import Order581RowZip

namespace GeneralOddShell.Order581
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,291,291),(0,0,291,291)]
theorem pass289 : (List.range' 289 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 581 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 581 S fastBox 289 e)
  · rfl
  · decide +kernel
def row290 : Array Cut := #[(0,1,291,291)]
theorem pass290 : (List.range' 290 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 581 S boxAt 290 e row290[e-290]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row290 290 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 581 S fastBox 290 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order581
