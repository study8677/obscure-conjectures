import QuarterGapClosure
import Order647RowZip

namespace GeneralOddShell.Order647
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row313 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass313 : (List.range' 313 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 313 e row313[e-313]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row313 313 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 313 e)
  · rfl
  · decide +kernel
def row314 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass314 : (List.range' 314 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 314 e row314[e-314]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row314 314 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 314 e)
  · rfl
  · decide +kernel
def row315 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass315 : (List.range' 315 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 315 e row315[e-315]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row315 315 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 315 e)
  · rfl
  · decide +kernel
def row316 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass316 : (List.range' 316 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 316 e row316[e-316]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row316 316 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 316 e)
  · rfl
  · decide +kernel
def row317 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass317 : (List.range' 317 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 317 e row317[e-317]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row317 317 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 317 e)
  · rfl
  · decide +kernel
def row318 : Array Cut := #[(0,1,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324),(0,0,324,324)]
theorem pass318 : (List.range' 318 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S boxAt 318 e row318[e-318]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row318 318 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 647 S fastBox 318 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order647
