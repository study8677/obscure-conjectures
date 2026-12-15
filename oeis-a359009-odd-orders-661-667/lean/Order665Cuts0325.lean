import QuarterGapClosure
import Order665RowZip

namespace GeneralOddShell.Order665
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass325 : (List.range' 325 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass326 : (List.range' 326 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass327 : (List.range' 327 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass328 : (List.range' 328 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass329 : (List.range' 329 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass330 : (List.range' 330 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order665
