import QuarterGapClosure
import Order651RowZip

namespace GeneralOddShell.Order651
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,326,326)]
theorem pass325 : (List.range' 325 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 325 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order651
