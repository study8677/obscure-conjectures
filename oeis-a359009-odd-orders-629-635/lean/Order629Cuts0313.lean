import QuarterGapClosure
import Order629RowZip

namespace GeneralOddShell.Order629
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row313 : Array Cut := #[(0,1,315,315),(0,0,315,315)]
theorem pass313 : (List.range' 313 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 629 S boxAt 313 e row313[e-313]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row313 313 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 629 S fastBox 313 e)
  · rfl
  · decide +kernel
def row314 : Array Cut := #[(0,1,315,315)]
theorem pass314 : (List.range' 314 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 629 S boxAt 314 e row314[e-314]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row314 314 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 629 S fastBox 314 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order629
