import QuarterGapClosure
import Order667RowZip

namespace GeneralOddShell.Order667
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row331 : Array Cut := #[(0,1,334,334),(0,0,334,334),(0,0,334,334)]
theorem pass331 : (List.range' 331 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S boxAt 331 e row331[e-331]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row331 331 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S fastBox 331 e)
  · rfl
  · decide +kernel
def row332 : Array Cut := #[(0,1,334,334),(0,0,334,334)]
theorem pass332 : (List.range' 332 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S boxAt 332 e row332[e-332]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row332 332 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S fastBox 332 e)
  · rfl
  · decide +kernel
def row333 : Array Cut := #[(0,1,334,334)]
theorem pass333 : (List.range' 333 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S boxAt 333 e row333[e-333]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row333 333 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 667 S fastBox 333 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order667
