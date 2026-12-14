import QuarterGapClosure
import Order445RowZip

namespace GeneralOddShell.Order445
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row211 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass211 : (List.range' 211 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 211 e row211[e-211]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row211 211 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 211 e)
  · rfl
  · decide +kernel
def row212 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass212 : (List.range' 212 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 212 e row212[e-212]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row212 212 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 212 e)
  · rfl
  · decide +kernel
def row213 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass213 : (List.range' 213 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 213 e row213[e-213]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row213 213 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 213 e)
  · rfl
  · decide +kernel
def row214 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass214 : (List.range' 214 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 214 e row214[e-214]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row214 214 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 214 e)
  · rfl
  · decide +kernel
def row215 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass215 : (List.range' 215 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 215 e row215[e-215]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row215 215 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 215 e)
  · rfl
  · decide +kernel
def row216 : Array Cut := #[(0,1,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223),(0,0,223,223)]
theorem pass216 : (List.range' 216 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S boxAt 216 e row216[e-216]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row216 216 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 445 S fastBox 216 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order445
