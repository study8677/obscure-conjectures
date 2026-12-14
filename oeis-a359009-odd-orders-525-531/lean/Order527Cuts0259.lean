import QuarterGapClosure
import Order527RowZip

namespace GeneralOddShell.Order527
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,264,264),(0,0,264,264),(0,0,264,264),(0,0,264,264),(0,0,264,264)]
theorem pass259 : (List.range' 259 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S fastBox 259 e)
  · rfl
  · decide +kernel
def row260 : Array Cut := #[(0,1,264,264),(0,0,264,264),(0,0,264,264),(0,0,264,264)]
theorem pass260 : (List.range' 260 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S boxAt 260 e row260[e-260]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row260 260 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S fastBox 260 e)
  · rfl
  · decide +kernel
def row261 : Array Cut := #[(0,1,264,264),(0,0,264,264),(0,0,264,264)]
theorem pass261 : (List.range' 261 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S boxAt 261 e row261[e-261]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row261 261 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S fastBox 261 e)
  · rfl
  · decide +kernel
def row262 : Array Cut := #[(0,1,264,264),(0,0,264,264)]
theorem pass262 : (List.range' 262 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S boxAt 262 e row262[e-262]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row262 262 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S fastBox 262 e)
  · rfl
  · decide +kernel
def row263 : Array Cut := #[(0,1,264,264)]
theorem pass263 : (List.range' 263 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S boxAt 263 e row263[e-263]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row263 263 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 527 S fastBox 263 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order527
