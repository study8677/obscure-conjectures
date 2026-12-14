import QuarterGapClosure
import Order537RowZip

namespace GeneralOddShell.Order537
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row253 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass253 : (List.range' 253 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 253 e row253[e-253]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row253 253 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 253 e)
  · rfl
  · decide +kernel
def row254 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass254 : (List.range' 254 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 254 e row254[e-254]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row254 254 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 254 e)
  · rfl
  · decide +kernel
def row255 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass255 : (List.range' 255 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 255 e row255[e-255]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row255 255 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 255 e)
  · rfl
  · decide +kernel
def row256 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass256 : (List.range' 256 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 256 e row256[e-256]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row256 256 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 256 e)
  · rfl
  · decide +kernel
def row257 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass257 : (List.range' 257 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 257 e row257[e-257]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row257 257 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 257 e)
  · rfl
  · decide +kernel
def row258 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass258 : (List.range' 258 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 258 e row258[e-258]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row258 258 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 258 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order537
