import QuarterGapClosure
import Order459RowZip

namespace GeneralOddShell.Order459
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row229 : Array Cut := #[(0,1,230,230)]
theorem pass229 : (List.range' 229 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 459 S boxAt 229 e row229[e-229]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row229 229 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 459 S fastBox 229 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order459
