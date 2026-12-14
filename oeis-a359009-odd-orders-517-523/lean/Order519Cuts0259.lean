import QuarterGapClosure
import Order519RowZip

namespace GeneralOddShell.Order519
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,260,260)]
theorem pass259 : (List.range' 259 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 519 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 519 S fastBox 259 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order519
