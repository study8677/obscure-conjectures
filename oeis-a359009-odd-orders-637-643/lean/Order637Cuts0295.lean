import QuarterGapClosure
import Order637RowZip

namespace GeneralOddShell.Order637
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass295 : (List.range' 295 24).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 24 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass296 : (List.range' 296 23).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 23 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 296 e)
  · rfl
  · decide +kernel
def row297 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass297 : (List.range' 297 22).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 297 e row297[e-297]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row297 297 22 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 297 e)
  · rfl
  · decide +kernel
def row298 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass298 : (List.range' 298 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 298 e row298[e-298]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row298 298 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 298 e)
  · rfl
  · decide +kernel
def row299 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass299 : (List.range' 299 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 299 e row299[e-299]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row299 299 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 299 e)
  · rfl
  · decide +kernel
def row300 : Array Cut := #[(0,1,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319),(0,0,319,319)]
theorem pass300 : (List.range' 300 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S boxAt 300 e row300[e-300]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row300 300 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 637 S fastBox 300 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order637
