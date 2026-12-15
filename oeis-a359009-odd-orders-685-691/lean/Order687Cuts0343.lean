import QuarterGapClosure
import Order687RowZip

namespace GeneralOddShell.Order687
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row343 : Array Cut := #[(0,1,344,344)]
theorem pass343 : (List.range' 343 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 687 S boxAt 343 e row343[e-343]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row343 343 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 687 S fastBox 343 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order687
