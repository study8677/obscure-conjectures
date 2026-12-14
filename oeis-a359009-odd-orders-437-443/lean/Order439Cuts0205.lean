import QuarterGapClosure
import Order439RowZip

namespace GeneralOddShell.Order439
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row205 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass205 : (List.range' 205 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 205 e row205[e-205]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row205 205 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 205 e)
  · rfl
  · decide +kernel
def row206 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass206 : (List.range' 206 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 206 e row206[e-206]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row206 206 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 206 e)
  · rfl
  · decide +kernel
def row207 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass207 : (List.range' 207 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 207 e row207[e-207]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row207 207 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 207 e)
  · rfl
  · decide +kernel
def row208 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass208 : (List.range' 208 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 208 e row208[e-208]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row208 208 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 208 e)
  · rfl
  · decide +kernel
def row209 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass209 : (List.range' 209 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 209 e row209[e-209]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row209 209 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 209 e)
  · rfl
  · decide +kernel
def row210 : Array Cut := #[(0,1,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220),(0,0,220,220)]
theorem pass210 : (List.range' 210 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S boxAt 210 e row210[e-210]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row210 210 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 439 S fastBox 210 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order439
