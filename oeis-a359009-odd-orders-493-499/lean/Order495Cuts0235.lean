import QuarterGapClosure
import Order495RowZip

namespace GeneralOddShell.Order495
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row235 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass235 : (List.range' 235 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 235 e row235[e-235]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row235 235 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 235 e)
  · rfl
  · decide +kernel
def row236 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass236 : (List.range' 236 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 236 e row236[e-236]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row236 236 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 236 e)
  · rfl
  · decide +kernel
def row237 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass237 : (List.range' 237 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 237 e row237[e-237]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row237 237 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 237 e)
  · rfl
  · decide +kernel
def row238 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass238 : (List.range' 238 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 238 e row238[e-238]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row238 238 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 238 e)
  · rfl
  · decide +kernel
def row239 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass239 : (List.range' 239 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 239 e row239[e-239]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row239 239 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 239 e)
  · rfl
  · decide +kernel
def row240 : Array Cut := #[(0,1,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248),(0,0,248,248)]
theorem pass240 : (List.range' 240 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S boxAt 240 e row240[e-240]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row240 240 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 495 S fastBox 240 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order495
