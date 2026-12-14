import QuarterGapClosure
import Order465RowZip

namespace GeneralOddShell.Order465
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass211 : (List.range' 211 22).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 22 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 211 e)
  · rfl
  · decide +kernel
def row212 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass212 : (List.range' 212 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 212 e row212[e-212]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row212 212 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 212 e)
  · rfl
  · decide +kernel
def row213 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass213 : (List.range' 213 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 213 e row213[e-213]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row213 213 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 213 e)
  · rfl
  · decide +kernel
def row214 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass214 : (List.range' 214 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 214 e row214[e-214]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row214 214 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 214 e)
  · rfl
  · decide +kernel
def row215 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass215 : (List.range' 215 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 215 e row215[e-215]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row215 215 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 215 e)
  · rfl
  · decide +kernel
def row216 : Array Cut := #[(0,1,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233),(0,0,233,233)]
theorem pass216 : (List.range' 216 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S boxAt 216 e row216[e-216]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row216 216 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 465 S fastBox 216 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order465
