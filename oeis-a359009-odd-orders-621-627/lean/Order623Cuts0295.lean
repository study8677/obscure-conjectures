import QuarterGapClosure
import Order623RowZip

namespace GeneralOddShell.Order623
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass295 : (List.range' 295 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass296 : (List.range' 296 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 296 e)
  · rfl
  · decide +kernel
def row297 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass297 : (List.range' 297 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 297 e row297[e-297]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row297 297 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 297 e)
  · rfl
  · decide +kernel
def row298 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass298 : (List.range' 298 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 298 e row298[e-298]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row298 298 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 298 e)
  · rfl
  · decide +kernel
def row299 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass299 : (List.range' 299 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 299 e row299[e-299]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row299 299 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 299 e)
  · rfl
  · decide +kernel
def row300 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass300 : (List.range' 300 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 300 e row300[e-300]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row300 300 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 300 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order623
