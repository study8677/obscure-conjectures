import QuarterGapClosure
import Order435RowZip

namespace GeneralOddShell.Order435
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,218,218)]
theorem pass217 : (List.range' 217 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 435 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 435 S fastBox 217 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order435
