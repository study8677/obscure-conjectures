import QuarterGapClosure
import Order437RowZip

namespace GeneralOddShell.Order437
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row217 : Array Cut := #[(0,1,219,219),(0,0,219,219)]
theorem pass217 : (List.range' 217 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 437 S boxAt 217 e row217[e-217]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row217 217 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 437 S fastBox 217 e)
  · rfl
  · decide +kernel
def row218 : Array Cut := #[(0,1,219,219)]
theorem pass218 : (List.range' 218 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 437 S boxAt 218 e row218[e-218]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row218 218 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 437 S fastBox 218 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order437
