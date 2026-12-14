import QuarterGapClosure
import Order535RowZip

namespace GeneralOddShell.Order535
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,268,268),(0,0,268,268),(0,0,268,268)]
theorem pass265 : (List.range' 265 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S fastBox 265 e)
  · rfl
  · decide +kernel
def row266 : Array Cut := #[(0,1,268,268),(0,0,268,268)]
theorem pass266 : (List.range' 266 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S boxAt 266 e row266[e-266]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row266 266 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S fastBox 266 e)
  · rfl
  · decide +kernel
def row267 : Array Cut := #[(0,1,268,268)]
theorem pass267 : (List.range' 267 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S boxAt 267 e row267[e-267]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row267 267 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 535 S fastBox 267 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order535
