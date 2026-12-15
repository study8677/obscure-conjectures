import QuarterGapClosure
import Order689RowZip

namespace GeneralOddShell.Order689
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass325 : (List.range' 325 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass326 : (List.range' 326 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 326 e)
  · rfl
  · decide +kernel
def row327 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass327 : (List.range' 327 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 327 e row327[e-327]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row327 327 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 327 e)
  · rfl
  · decide +kernel
def row328 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass328 : (List.range' 328 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 328 e row328[e-328]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row328 328 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 328 e)
  · rfl
  · decide +kernel
def row329 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass329 : (List.range' 329 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 329 e row329[e-329]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row329 329 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 329 e)
  · rfl
  · decide +kernel
def row330 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass330 : (List.range' 330 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 330 e row330[e-330]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row330 330 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 330 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order689
