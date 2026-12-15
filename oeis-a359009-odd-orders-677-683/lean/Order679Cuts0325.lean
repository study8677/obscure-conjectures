import QuarterGapClosure
import Order679RowZip

namespace GeneralOddShell.Order679
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass325 : (List.range' 325 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass326 : (List.range' 326 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass327 : (List.range' 327 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass328 : (List.range' 328 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass329 : (List.range' 329 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340),(0,0,340,340)]
theorem pass330 : (List.range' 330 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 679 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order679
