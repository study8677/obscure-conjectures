import QuarterGapClosure
import Order451RowZip

namespace GeneralOddShell.Order451
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass205 : (List.range' 205 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 205 e)
  · rfl
  · decide +kernel
def row206 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass206 : (List.range' 206 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 206 e row206[e-206]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row206 206 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 206 e)
  · rfl
  · decide +kernel
def row207 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass207 : (List.range' 207 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 207 e row207[e-207]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row207 207 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 207 e)
  · rfl
  · decide +kernel
def row208 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass208 : (List.range' 208 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 208 e row208[e-208]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row208 208 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 208 e)
  · rfl
  · decide +kernel
def row209 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass209 : (List.range' 209 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 209 e row209[e-209]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row209 209 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 209 e)
  · rfl
  · decide +kernel
def row210 : Array Cut := #[(0,1,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226),(0,0,226,226)]
theorem pass210 : (List.range' 210 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S boxAt 210 e row210[e-210]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row210 210 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 451 S fastBox 210 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order451
