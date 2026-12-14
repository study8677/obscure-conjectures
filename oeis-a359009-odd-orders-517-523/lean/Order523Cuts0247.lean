import QuarterGapClosure
import Order523RowZip

namespace GeneralOddShell.Order523
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass247 : (List.range' 247 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 247 e)
  · rfl
  · decide +kernel
def row248 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass248 : (List.range' 248 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 248 e row248[e-248]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row248 248 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 248 e)
  · rfl
  · decide +kernel
def row249 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass249 : (List.range' 249 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 249 e row249[e-249]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row249 249 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 249 e)
  · rfl
  · decide +kernel
def row250 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass250 : (List.range' 250 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 250 e row250[e-250]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row250 250 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 250 e)
  · rfl
  · decide +kernel
def row251 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass251 : (List.range' 251 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 251 e row251[e-251]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row251 251 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 251 e)
  · rfl
  · decide +kernel
def row252 : Array Cut := #[(0,1,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262),(0,0,262,262)]
theorem pass252 : (List.range' 252 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S boxAt 252 e row252[e-252]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row252 252 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 523 S fastBox 252 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order523
