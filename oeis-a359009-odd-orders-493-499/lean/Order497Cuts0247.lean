import QuarterGapClosure
import Order497RowZip

namespace GeneralOddShell.Order497
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,249,249),(0,0,249,249)]
theorem pass247 : (List.range' 247 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 497 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 497 S fastBox 247 e)
  · rfl
  · decide +kernel
def row248 : Array Cut := #[(0,1,249,249)]
theorem pass248 : (List.range' 248 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 497 S boxAt 248 e row248[e-248]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row248 248 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 497 S fastBox 248 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order497
