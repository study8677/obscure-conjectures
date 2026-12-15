import QuarterGapClosure
import Order675RowZip

namespace GeneralOddShell.Order675
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,338,338)]
theorem pass337 : (List.range' 337 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 675 S fastBox 337 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order675
