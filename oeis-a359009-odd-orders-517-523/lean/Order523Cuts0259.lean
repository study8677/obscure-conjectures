import QuarterGapClosure
import Order523RowZip

namespace GeneralOddShell.Order523
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass259 : (List.range' 259 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 259 e)
  · rfl
  · decide +kernel
def row260 : Array Cut := #[(0,1,262,262),(0,0,262,262)]
theorem pass260 : (List.range' 260 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 260 e row260[e-260]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row260 260 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 260 e)
  · rfl
  · decide +kernel
def row261 : Array Cut := #[(0,1,262,262)]
theorem pass261 : (List.range' 261 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 261 e row261[e-261]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row261 261 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 261 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order523
