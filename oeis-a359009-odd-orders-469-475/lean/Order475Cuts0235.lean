import QuarterGapClosure
import Order475RowZip

namespace GeneralOddShell.Order475
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,238,238),(0,0,238,238),(0,0,238,238)]
theorem pass235 : (List.range' 235 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,238,238),(0,0,238,238)]
theorem pass236 : (List.range' 236 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S fastBox 236 e)
  · rfl
  · decide +kernel
def row237 : Array Cut := #[(0,1,238,238)]
theorem pass237 : (List.range' 237 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S boxAt 237 e row237[e-237]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row237 237 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 475 S fastBox 237 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order475
