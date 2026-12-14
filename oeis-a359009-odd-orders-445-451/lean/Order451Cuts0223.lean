import QuarterGapClosure
import Order451RowZip

namespace GeneralOddShell.Order451
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row223 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass223 : (List.range' 223 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 223 e row223[e-223]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row223 223 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 223 e)
  · rfl
  · decide +kernel
def row224 : Array Cut := #[(0,1,226,226),(0,0,226,226)]
theorem pass224 : (List.range' 224 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 224 e row224[e-224]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row224 224 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 224 e)
  · rfl
  · decide +kernel
def row225 : Array Cut := #[(0,1,226,226)]
theorem pass225 : (List.range' 225 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 225 e row225[e-225]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row225 225 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 225 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order451
