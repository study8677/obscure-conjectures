import QuarterGapClosure
import Order591RowZip

namespace GeneralOddShell.Order591
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row295 : Array Cut := #[(0,1,296,296)]
theorem pass295 : (List.range' 295 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 591 S boxAt 295 e row295[e-295]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row295 295 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 591 S fastBox 295 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order591
