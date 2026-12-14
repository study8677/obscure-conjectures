import QuarterGapClosure
import Order427RowZip

namespace GeneralOddShell.Order427
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass211 : (List.range' 211 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 211 e)
  · rfl
  · decide +kernel
def row212 : Array Cut := #[(0,1,214,214),(0,0,214,214)]
theorem pass212 : (List.range' 212 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 212 e row212[e-212]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row212 212 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 212 e)
  · rfl
  · decide +kernel
def row213 : Array Cut := #[(0,1,214,214)]
theorem pass213 : (List.range' 213 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 213 e row213[e-213]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row213 213 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 213 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order427
