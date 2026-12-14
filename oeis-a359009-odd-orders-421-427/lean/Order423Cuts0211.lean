import QuarterGapClosure
import Order423RowZip

namespace GeneralOddShell.Order423
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,212,212)]
theorem pass211 : (List.range' 211 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 423 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 423 S fastBox 211 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order423
