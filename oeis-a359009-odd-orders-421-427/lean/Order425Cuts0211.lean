import QuarterGapClosure
import Order425RowZip

namespace GeneralOddShell.Order425
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,213,213),(0,0,213,213)]
theorem pass211 : (List.range' 211 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 211 e)
  · rfl
  · decide +kernel
def row212 : Array Cut := #[(0,1,213,213)]
theorem pass212 : (List.range' 212 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 212 e row212[e-212]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row212 212 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 212 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order425
