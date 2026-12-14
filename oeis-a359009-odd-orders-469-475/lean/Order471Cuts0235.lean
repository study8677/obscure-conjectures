import QuarterGapClosure
import Order471RowZip

namespace GeneralOddShell.Order471
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,236,236)]
theorem pass235 : (List.range' 235 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 471 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 471 S fastBox 235 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order471
