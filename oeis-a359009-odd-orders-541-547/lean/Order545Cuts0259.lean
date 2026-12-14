import QuarterGapClosure
import Order545RowZip

namespace GeneralOddShell.Order545
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row259 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass259 : (List.range' 259 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 259 e row259[e-259]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row259 259 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 259 e)
  · rfl
  · decide +kernel
def row260 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass260 : (List.range' 260 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 260 e row260[e-260]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row260 260 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 260 e)
  · rfl
  · decide +kernel
def row261 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass261 : (List.range' 261 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 261 e row261[e-261]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row261 261 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 261 e)
  · rfl
  · decide +kernel
def row262 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass262 : (List.range' 262 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 262 e row262[e-262]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row262 262 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 262 e)
  · rfl
  · decide +kernel
def row263 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass263 : (List.range' 263 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 263 e row263[e-263]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row263 263 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 263 e)
  · rfl
  · decide +kernel
def row264 : Array Cut := #[(0,1,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273),(0,0,273,273)]
theorem pass264 : (List.range' 264 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S boxAt 264 e row264[e-264]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row264 264 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 545 S fastBox 264 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order545
