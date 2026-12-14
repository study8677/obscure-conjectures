import QuarterGapClosure
import Order579RowZip

namespace GeneralOddShell.Order579
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,290,290)]
theorem pass289 : (List.range' 289 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 579 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 579 S fastBox 289 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order579
