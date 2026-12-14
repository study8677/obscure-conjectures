import QuarterGapClosure
import Order411RowZip

namespace GeneralOddShell.Order411
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,206,206)]
theorem pass205 : (List.range' 205 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 411 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 411 S fastBox 205 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order411
