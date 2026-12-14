import QuarterGapClosure
import Order483RowZip

namespace GeneralOddShell.Order483
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row241 : Array Cut := #[(0,1,242,242)]
theorem pass241 : (List.range' 241 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 483 S boxAt 241 e row241[e-241]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row241 241 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 483 S fastBox 241 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order483
