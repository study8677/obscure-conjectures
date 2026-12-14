import QuarterGapClosure
import Order525RowZip

namespace GeneralOddShell.Order525
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,263,263),(0,0,263,263),(0,0,263,263),(0,0,263,263)]
theorem pass259 : (List.range' 259 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S fastBox 259 e)
  · rfl
  · decide +kernel
def row260 : Array Cut := #[(0,1,263,263),(0,0,263,263),(0,0,263,263)]
theorem pass260 : (List.range' 260 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S boxAt 260 e row260[e-260]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row260 260 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S fastBox 260 e)
  · rfl
  · decide +kernel
def row261 : Array Cut := #[(0,1,263,263),(0,0,263,263)]
theorem pass261 : (List.range' 261 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S boxAt 261 e row261[e-261]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row261 261 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S fastBox 261 e)
  · rfl
  · decide +kernel
def row262 : Array Cut := #[(0,1,263,263)]
theorem pass262 : (List.range' 262 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S boxAt 262 e row262[e-262]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row262 262 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 525 S fastBox 262 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order525
