import QuarterGapClosure
import Order645RowZip

namespace GeneralOddShell.Order645
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row313 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass313 : (List.range' 313 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 313 e row313[e-313]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row313 313 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 313 e)
  · rfl
  · decide +kernel
def row314 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass314 : (List.range' 314 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 314 e row314[e-314]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row314 314 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 314 e)
  · rfl
  · decide +kernel
def row315 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass315 : (List.range' 315 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 315 e row315[e-315]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row315 315 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 315 e)
  · rfl
  · decide +kernel
def row316 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass316 : (List.range' 316 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 316 e row316[e-316]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row316 316 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 316 e)
  · rfl
  · decide +kernel
def row317 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass317 : (List.range' 317 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 317 e row317[e-317]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row317 317 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 317 e)
  · rfl
  · decide +kernel
def row318 : Array Cut := #[(0,1,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323),(0,0,323,323)]
theorem pass318 : (List.range' 318 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S boxAt 318 e row318[e-318]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row318 318 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 645 S fastBox 318 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order645
