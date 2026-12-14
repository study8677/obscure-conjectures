import QuarterGapClosure
import Order537RowZip

namespace GeneralOddShell.Order537
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass265 : (List.range' 265 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 265 e)
  · rfl
  · decide +kernel
def row266 : Array Cut := #[(0,1,269,269),(0,0,269,269),(0,0,269,269)]
theorem pass266 : (List.range' 266 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 266 e row266[e-266]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row266 266 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 266 e)
  · rfl
  · decide +kernel
def row267 : Array Cut := #[(0,1,269,269),(0,0,269,269)]
theorem pass267 : (List.range' 267 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 267 e row267[e-267]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row267 267 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 267 e)
  · rfl
  · decide +kernel
def row268 : Array Cut := #[(0,1,269,269)]
theorem pass268 : (List.range' 268 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S boxAt 268 e row268[e-268]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row268 268 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 537 S fastBox 268 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order537
