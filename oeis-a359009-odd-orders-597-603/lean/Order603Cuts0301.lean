import QuarterGapClosure
import Order603RowZip

namespace GeneralOddShell.Order603
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row301 : Array Cut := #[(0,1,302,302)]
theorem pass301 : (List.range' 301 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 603 S boxAt 301 e row301[e-301]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row301 301 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 603 S fastBox 301 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order603
