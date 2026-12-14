import QuarterGapClosure
import Order431RowZip

namespace GeneralOddShell.Order431
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass211 : (List.range' 211 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 211 e)
  · rfl
  · decide +kernel
def row212 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass212 : (List.range' 212 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 212 e row212[e-212]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row212 212 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 212 e)
  · rfl
  · decide +kernel
def row213 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass213 : (List.range' 213 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 213 e row213[e-213]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row213 213 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 213 e)
  · rfl
  · decide +kernel
def row214 : Array Cut := #[(0,1,216,216),(0,0,216,216)]
theorem pass214 : (List.range' 214 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 214 e row214[e-214]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row214 214 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 214 e)
  · rfl
  · decide +kernel
def row215 : Array Cut := #[(0,1,216,216)]
theorem pass215 : (List.range' 215 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 215 e row215[e-215]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row215 215 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 215 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order431
