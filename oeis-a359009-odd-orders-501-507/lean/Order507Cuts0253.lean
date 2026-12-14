import QuarterGapClosure
import Order507RowZip

namespace GeneralOddShell.Order507
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row253 : Array Cut := #[(0,1,254,254)]
theorem pass253 : (List.range' 253 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 253 e row253[e-253]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row253 253 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 253 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order507
