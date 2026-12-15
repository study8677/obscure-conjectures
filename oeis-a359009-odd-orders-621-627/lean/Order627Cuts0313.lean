import QuarterGapClosure
import Order627RowZip

namespace GeneralOddShell.Order627
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row313 : Array Cut := #[(0,1,314,314)]
theorem pass313 : (List.range' 313 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 627 S boxAt 313 e row313[e-313]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row313 313 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 627 S fastBox 313 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order627
