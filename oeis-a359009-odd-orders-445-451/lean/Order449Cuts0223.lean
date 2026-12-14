import QuarterGapClosure
import Order449RowZip

namespace GeneralOddShell.Order449
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row223 : Array Cut := #[(0,1,225,225),(0,0,225,225)]
theorem pass223 : (List.range' 223 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 223 e row223[e-223]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row223 223 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 223 e)
  · rfl
  · decide +kernel
def row224 : Array Cut := #[(0,1,225,225)]
theorem pass224 : (List.range' 224 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S boxAt 224 e row224[e-224]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row224 224 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 449 S fastBox 224 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order449
