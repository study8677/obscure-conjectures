import QuarterGapClosure
import Order461RowZip

namespace GeneralOddShell.Order461
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row229 : Array Cut := #[(0,1,231,231),(0,0,231,231)]
theorem pass229 : (List.range' 229 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 229 e row229[e-229]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row229 229 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 229 e)
  · rfl
  · decide +kernel
def row230 : Array Cut := #[(0,1,231,231)]
theorem pass230 : (List.range' 230 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 230 e row230[e-230]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row230 230 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 230 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order461
