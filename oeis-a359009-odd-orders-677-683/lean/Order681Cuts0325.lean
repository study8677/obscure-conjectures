import QuarterGapClosure
import Order681RowZip

namespace GeneralOddShell.Order681
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass325 : (List.range' 325 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass326 : (List.range' 326 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass327 : (List.range' 327 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass328 : (List.range' 328 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass329 : (List.range' 329 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341),(0,0,341,341)]
theorem pass330 : (List.range' 330 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 681 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order681
