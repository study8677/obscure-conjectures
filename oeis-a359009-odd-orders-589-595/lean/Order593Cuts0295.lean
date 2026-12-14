import QuarterGapClosure
import Order593RowZip

namespace GeneralOddShell.Order593
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,297,297),(0,0,297,297)]
theorem pass295 : (List.range' 295 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 593 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 593 S fastBox 295 e)
  · rfl
  · decide +kernel
def row296 : Array Cut := #[(0,1,297,297)]
theorem pass296 : (List.range' 296 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 593 S boxAt 296 e row296[e-296]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row296 296 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 593 S fastBox 296 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order593
