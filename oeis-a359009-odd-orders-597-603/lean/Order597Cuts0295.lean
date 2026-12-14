import QuarterGapClosure
import Order597RowZip

namespace GeneralOddShell.Order597
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass295 : (List.range' 295 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass296 : (List.range' 296 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 296 e)
  · rfl
  · decide +kernel
def row297 : Array Cut := #[(0,1,299,299),(0,0,299,299)]
theorem pass297 : (List.range' 297 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 297 e row297[e-297]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row297 297 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 297 e)
  · rfl
  · decide +kernel
def row298 : Array Cut := #[(0,1,299,299)]
theorem pass298 : (List.range' 298 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 298 e row298[e-298]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row298 298 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 298 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order597
