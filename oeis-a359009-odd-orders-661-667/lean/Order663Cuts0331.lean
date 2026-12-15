import QuarterGapClosure
import Order663RowZip

namespace GeneralOddShell.Order663
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row331 : Array Cut := #[(0,1,332,332)]
theorem pass331 : (List.range' 331 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 663 S boxAt 331 e row331[e-331]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row331 331 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 663 S fastBox 331 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order663
