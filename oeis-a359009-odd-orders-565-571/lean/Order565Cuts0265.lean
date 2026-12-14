import QuarterGapClosure
import Order565RowZip

namespace GeneralOddShell.Order565
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass265 : (List.range' 265 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 265 e)
  · rfl
  · decide +kernel
def row266 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass266 : (List.range' 266 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 266 e row266[e-266]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row266 266 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 266 e)
  · rfl
  · decide +kernel
def row267 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass267 : (List.range' 267 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 267 e row267[e-267]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row267 267 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 267 e)
  · rfl
  · decide +kernel
def row268 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass268 : (List.range' 268 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 268 e row268[e-268]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row268 268 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 268 e)
  · rfl
  · decide +kernel
def row269 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass269 : (List.range' 269 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 269 e row269[e-269]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row269 269 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 269 e)
  · rfl
  · decide +kernel
def row270 : Array Cut := #[(0,1,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283),(0,0,283,283)]
theorem pass270 : (List.range' 270 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S boxAt 270 e row270[e-270]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row270 270 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 565 S fastBox 270 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order565
