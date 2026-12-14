import QuarterGapClosure
import Order495RowZip

namespace GeneralOddShell.Order495
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,248,248)]
theorem pass247 : (List.range' 247 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 247 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order495
