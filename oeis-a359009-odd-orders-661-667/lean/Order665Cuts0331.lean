import QuarterGapClosure
import Order665RowZip

namespace GeneralOddShell.Order665
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row331 : Array Cut := #[(0,1,333,333),(0,0,333,333)]
theorem pass331 : (List.range' 331 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 331 e row331[e-331]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row331 331 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 331 e)
  · rfl
  · decide +kernel
def row332 : Array Cut := #[(0,1,333,333)]
theorem pass332 : (List.range' 332 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 332 e row332[e-332]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row332 332 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 332 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order665
