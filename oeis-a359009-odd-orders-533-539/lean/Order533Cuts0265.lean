import QuarterGapClosure
import Order533RowZip

namespace GeneralOddShell.Order533
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,267,267),(0,0,267,267)]
theorem pass265 : (List.range' 265 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 533 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 533 S fastBox 265 e)
  · rfl
  · decide +kernel
def row266 : Array Cut := #[(0,1,267,267)]
theorem pass266 : (List.range' 266 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 533 S boxAt 266 e row266[e-266]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row266 266 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 533 S fastBox 266 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order533
