import QuarterGapClosure
import Order657RowZip

namespace GeneralOddShell.Order657
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,329,329),(0,0,329,329),(0,0,329,329),(0,0,329,329)]
theorem pass325 : (List.range' 325 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,329,329),(0,0,329,329),(0,0,329,329)]
theorem pass326 : (List.range' 326 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,329,329),(0,0,329,329)]
theorem pass327 : (List.range' 327 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,329,329)]
theorem pass328 : (List.range' 328 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 657 S fastBox 328 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order657
