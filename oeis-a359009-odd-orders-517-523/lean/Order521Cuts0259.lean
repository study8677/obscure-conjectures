import QuarterGapClosure
import Order521RowZip

namespace GeneralOddShell.Order521
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,261,261),(0,0,261,261)]
theorem pass259 : (List.range' 259 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 259 e)
  · rfl
  · decide +kernel
def row260 : Array Cut := #[(0,1,261,261)]
theorem pass260 : (List.range' 260 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 260 e row260[e-260]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row260 260 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 260 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order521
