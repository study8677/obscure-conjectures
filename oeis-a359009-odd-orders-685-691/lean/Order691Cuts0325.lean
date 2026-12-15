import QuarterGapClosure
import Order691RowZip

namespace GeneralOddShell.Order691
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass325 : (List.range' 325 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass326 : (List.range' 326 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass327 : (List.range' 327 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass328 : (List.range' 328 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass329 : (List.range' 329 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass330 : (List.range' 330 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order691
