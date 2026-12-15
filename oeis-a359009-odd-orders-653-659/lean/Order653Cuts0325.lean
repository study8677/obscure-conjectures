import QuarterGapClosure
import Order653RowZip

namespace GeneralOddShell.Order653
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row325 : Array Cut := #[(0,1,327,327),(0,0,327,327)]
theorem pass325 : (List.range' 325 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 653 S boxAt 325 e row325[e-325]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row325 325 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 653 S fastBox 325 e)
  · rfl
  · decide +kernel
def row326 : Array Cut := #[(0,1,327,327)]
theorem pass326 : (List.range' 326 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 653 S boxAt 326 e row326[e-326]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row326 326 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 653 S fastBox 326 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order653
