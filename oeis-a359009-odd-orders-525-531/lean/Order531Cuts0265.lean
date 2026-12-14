import QuarterGapClosure
import Order531RowZip

namespace GeneralOddShell.Order531
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,266,266)]
theorem pass265 : (List.range' 265 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 531 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 531 S fastBox 265 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order531
