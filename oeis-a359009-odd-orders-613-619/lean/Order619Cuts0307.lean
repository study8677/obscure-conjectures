import QuarterGapClosure
import Order619RowZip

namespace GeneralOddShell.Order619
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,310,310),(0,0,310,310),(0,0,310,310)]
theorem pass307 : (List.range' 307 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S fastBox 307 e)
  · rfl
  · decide +kernel
def row308 : Array Cut := #[(0,1,310,310),(0,0,310,310)]
theorem pass308 : (List.range' 308 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S boxAt 308 e row308[e-308]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row308 308 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S fastBox 308 e)
  · rfl
  · decide +kernel
def row309 : Array Cut := #[(0,1,310,310)]
theorem pass309 : (List.range' 309 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S boxAt 309 e row309[e-309]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row309 309 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 619 S fastBox 309 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order619
