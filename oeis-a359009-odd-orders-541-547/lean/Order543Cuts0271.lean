import QuarterGapClosure
import Order543RowZip

namespace GeneralOddShell.Order543
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row271 : Array Cut := #[(0,1,272,272)]
theorem pass271 : (List.range' 271 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 543 S boxAt 271 e row271[e-271]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row271 271 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 543 S fastBox 271 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order543
