import QuarterGapClosure
import Order659RowZip

namespace GeneralOddShell.Order659
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,330,330),(0,0,330,330),(0,0,330,330),(0,0,330,330),(0,0,330,330)]
theorem pass325 : (List.range' 325 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,330,330),(0,0,330,330),(0,0,330,330),(0,0,330,330)]
theorem pass326 : (List.range' 326 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,330,330),(0,0,330,330),(0,0,330,330)]
theorem pass327 : (List.range' 327 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,330,330),(0,0,330,330)]
theorem pass328 : (List.range' 328 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,330,330)]
theorem pass329 : (List.range' 329 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 659 S fastBox 329 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order659
