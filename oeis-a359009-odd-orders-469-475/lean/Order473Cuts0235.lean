import QuarterGapClosure
import Order473RowZip

namespace GeneralOddShell.Order473
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,237,237),(0,0,237,237)]
theorem pass235 : (List.range' 235 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 473 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 473 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,237,237)]
theorem pass236 : (List.range' 236 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 473 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 473 S fastBox 236 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order473
