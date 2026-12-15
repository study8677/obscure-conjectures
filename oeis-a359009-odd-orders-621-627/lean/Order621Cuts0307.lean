import QuarterGapClosure
import Order621RowZip

namespace GeneralOddShell.Order621
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,311,311),(0,0,311,311),(0,0,311,311),(0,0,311,311)]
theorem pass307 : (List.range' 307 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S fastBox 307 e)
  · rfl
  · decide +kernel
def row308 : Array Cut := #[(0,1,311,311),(0,0,311,311),(0,0,311,311)]
theorem pass308 : (List.range' 308 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S boxAt 308 e row308[e-308]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row308 308 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S fastBox 308 e)
  · rfl
  · decide +kernel
def row309 : Array Cut := #[(0,1,311,311),(0,0,311,311)]
theorem pass309 : (List.range' 309 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S boxAt 309 e row309[e-309]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row309 309 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S fastBox 309 e)
  · rfl
  · decide +kernel
def row310 : Array Cut := #[(0,1,311,311)]
theorem pass310 : (List.range' 310 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S boxAt 310 e row310[e-310]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row310 310 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 621 S fastBox 310 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order621
