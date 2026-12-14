import QuarterGapClosure
import Order507RowZip

namespace GeneralOddShell.Order507
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row247 : Array Cut := #[(0,1,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254)]
theorem pass247 : (List.range' 247 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 247 e row247[e-247]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row247 247 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 247 e)
  · rfl
  · decide +kernel
def row248 : Array Cut := #[(0,1,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254)]
theorem pass248 : (List.range' 248 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 248 e row248[e-248]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row248 248 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 248 e)
  · rfl
  · decide +kernel
def row249 : Array Cut := #[(0,1,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254)]
theorem pass249 : (List.range' 249 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 249 e row249[e-249]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row249 249 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 249 e)
  · rfl
  · decide +kernel
def row250 : Array Cut := #[(0,1,254,254),(0,0,254,254),(0,0,254,254),(0,0,254,254)]
theorem pass250 : (List.range' 250 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 250 e row250[e-250]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row250 250 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 250 e)
  · rfl
  · decide +kernel
def row251 : Array Cut := #[(0,1,254,254),(0,0,254,254),(0,0,254,254)]
theorem pass251 : (List.range' 251 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 251 e row251[e-251]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row251 251 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 251 e)
  · rfl
  · decide +kernel
def row252 : Array Cut := #[(0,1,254,254),(0,0,254,254)]
theorem pass252 : (List.range' 252 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S boxAt 252 e row252[e-252]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row252 252 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 507 S fastBox 252 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order507
