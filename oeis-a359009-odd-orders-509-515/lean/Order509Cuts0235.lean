import QuarterGapClosure
import Order509RowZip

namespace GeneralOddShell.Order509
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass235 : (List.range' 235 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass236 : (List.range' 236 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 236 e)
  · rfl
  · decide +kernel
def row237 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass237 : (List.range' 237 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 237 e row237[e-237]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row237 237 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 237 e)
  · rfl
  · decide +kernel
def row238 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass238 : (List.range' 238 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 238 e row238[e-238]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row238 238 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 238 e)
  · rfl
  · decide +kernel
def row239 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass239 : (List.range' 239 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 239 e row239[e-239]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row239 239 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 239 e)
  · rfl
  · decide +kernel
def row240 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass240 : (List.range' 240 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 240 e row240[e-240]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row240 240 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 240 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order509
