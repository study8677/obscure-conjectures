import QuarterGapClosure
import Order553RowZip

namespace GeneralOddShell.Order553
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row265 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass265 : (List.range' 265 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 265 e row265[e-265]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row265 265 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 265 e)
  · rfl
  · decide +kernel
def row266 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass266 : (List.range' 266 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 266 e row266[e-266]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row266 266 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 266 e)
  · rfl
  · decide +kernel
def row267 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass267 : (List.range' 267 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 267 e row267[e-267]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row267 267 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 267 e)
  · rfl
  · decide +kernel
def row268 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass268 : (List.range' 268 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 268 e row268[e-268]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row268 268 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 268 e)
  · rfl
  · decide +kernel
def row269 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass269 : (List.range' 269 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 269 e row269[e-269]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row269 269 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 269 e)
  · rfl
  · decide +kernel
def row270 : Array Cut := #[(0,1,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277),(0,0,277,277)]
theorem pass270 : (List.range' 270 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S boxAt 270 e row270[e-270]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row270 270 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 553 S fastBox 270 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order553
