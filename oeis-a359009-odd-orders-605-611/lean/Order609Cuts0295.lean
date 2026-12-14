import QuarterGapClosure
import Order609RowZip

namespace GeneralOddShell.Order609
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass295 : (List.range' 295 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass296 : (List.range' 296 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 296 e)
  · rfl
  · decide +kernel
def row297 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass297 : (List.range' 297 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 297 e row297[e-297]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row297 297 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 297 e)
  · rfl
  · decide +kernel
def row298 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass298 : (List.range' 298 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 298 e row298[e-298]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row298 298 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 298 e)
  · rfl
  · decide +kernel
def row299 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass299 : (List.range' 299 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 299 e row299[e-299]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row299 299 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 299 e)
  · rfl
  · decide +kernel
def row300 : Array Cut := #[(0,1,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305),(0,0,305,305)]
theorem pass300 : (List.range' 300 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S boxAt 300 e row300[e-300]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row300 300 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 609 S fastBox 300 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order609
