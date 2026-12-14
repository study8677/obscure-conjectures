import QuarterGapClosure
import Order513RowZip

namespace GeneralOddShell.Order513
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row253 : Array Cut := #[(0,1,257,257),(0,0,257,257),(0,0,257,257),(0,0,257,257)]
theorem pass253 : (List.range' 253 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S boxAt 253 e row253[e-253]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row253 253 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S fastBox 253 e)
  · rfl
  · decide +kernel
def row254 : Array Cut := #[(0,1,257,257),(0,0,257,257),(0,0,257,257)]
theorem pass254 : (List.range' 254 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S boxAt 254 e row254[e-254]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row254 254 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S fastBox 254 e)
  · rfl
  · decide +kernel
def row255 : Array Cut := #[(0,1,257,257),(0,0,257,257)]
theorem pass255 : (List.range' 255 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S boxAt 255 e row255[e-255]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row255 255 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S fastBox 255 e)
  · rfl
  · decide +kernel
def row256 : Array Cut := #[(0,1,257,257)]
theorem pass256 : (List.range' 256 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S boxAt 256 e row256[e-256]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row256 256 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 513 S fastBox 256 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order513
