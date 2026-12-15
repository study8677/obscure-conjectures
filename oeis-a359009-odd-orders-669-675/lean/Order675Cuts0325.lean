import QuarterGapClosure
import Order675RowZip

namespace GeneralOddShell.Order675
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass325 : (List.range' 325 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass326 : (List.range' 326 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass327 : (List.range' 327 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass328 : (List.range' 328 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass329 : (List.range' 329 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338),(0,0,338,338)]
theorem pass330 : (List.range' 330 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order675
