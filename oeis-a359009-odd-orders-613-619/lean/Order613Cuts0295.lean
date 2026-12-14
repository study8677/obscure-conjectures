import QuarterGapClosure
import Order613RowZip

namespace GeneralOddShell.Order613
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass295 : (List.range' 295 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass296 : (List.range' 296 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 296 e)
  · rfl
  · decide +kernel
def row297 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass297 : (List.range' 297 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 297 e row297[e-297]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row297 297 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 297 e)
  · rfl
  · decide +kernel
def row298 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass298 : (List.range' 298 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 298 e row298[e-298]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row298 298 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 298 e)
  · rfl
  · decide +kernel
def row299 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass299 : (List.range' 299 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 299 e row299[e-299]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row299 299 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 299 e)
  · rfl
  · decide +kernel
def row300 : Array Cut := #[(0,1,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307),(0,0,307,307)]
theorem pass300 : (List.range' 300 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S boxAt 300 e row300[e-300]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row300 300 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 613 S fastBox 300 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order613
