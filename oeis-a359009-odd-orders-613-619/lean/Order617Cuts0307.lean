import QuarterGapClosure
import Order617RowZip

namespace GeneralOddShell.Order617
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,309,309),(0,0,309,309)]
theorem pass307 : (List.range' 307 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 617 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 617 S fastBox 307 e)
  · rfl
  · decide +kernel
def row308 : Array Cut := #[(0,1,309,309)]
theorem pass308 : (List.range' 308 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 617 S boxAt 308 e row308[e-308]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row308 308 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 617 S fastBox 308 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order617
