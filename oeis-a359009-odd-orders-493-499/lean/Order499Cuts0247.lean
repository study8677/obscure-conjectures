import QuarterGapClosure
import Order499RowZip

namespace GeneralOddShell.Order499
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,250,250),(0,0,250,250),(0,0,250,250)]
theorem pass247 : (List.range' 247 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S fastBox 247 e)
  · rfl
  · decide +kernel
def row248 : Array Cut := #[(0,1,250,250),(0,0,250,250)]
theorem pass248 : (List.range' 248 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S boxAt 248 e row248[e-248]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row248 248 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S fastBox 248 e)
  · rfl
  · decide +kernel
def row249 : Array Cut := #[(0,1,250,250)]
theorem pass249 : (List.range' 249 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S boxAt 249 e row249[e-249]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row249 249 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 499 S fastBox 249 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order499
