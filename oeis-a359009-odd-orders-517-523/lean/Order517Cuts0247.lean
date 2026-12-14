import QuarterGapClosure
import Order517RowZip

namespace GeneralOddShell.Order517
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass247 : (List.range' 247 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 247 e)
  · rfl
  · decide +kernel
def row248 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass248 : (List.range' 248 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 248 e row248[e-248]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row248 248 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 248 e)
  · rfl
  · decide +kernel
def row249 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass249 : (List.range' 249 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 249 e row249[e-249]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row249 249 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 249 e)
  · rfl
  · decide +kernel
def row250 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass250 : (List.range' 250 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 250 e row250[e-250]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row250 250 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 250 e)
  · rfl
  · decide +kernel
def row251 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass251 : (List.range' 251 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 251 e row251[e-251]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row251 251 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 251 e)
  · rfl
  · decide +kernel
def row252 : Array Cut := #[(0,1,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259),(0,0,259,259)]
theorem pass252 : (List.range' 252 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S boxAt 252 e row252[e-252]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row252 252 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 517 S fastBox 252 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order517
