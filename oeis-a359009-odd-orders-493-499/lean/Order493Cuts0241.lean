import QuarterGapClosure
import Order493RowZip

namespace GeneralOddShell.Order493
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row241 : Array Cut := #[(0,1,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247)]
theorem pass241 : (List.range' 241 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 241 e row241[e-241]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row241 241 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 241 e)
  · rfl
  · decide +kernel
def row242 : Array Cut := #[(0,1,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247)]
theorem pass242 : (List.range' 242 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 242 e row242[e-242]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row242 242 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 242 e)
  · rfl
  · decide +kernel
def row243 : Array Cut := #[(0,1,247,247),(0,0,247,247),(0,0,247,247),(0,0,247,247)]
theorem pass243 : (List.range' 243 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 243 e row243[e-243]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row243 243 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 243 e)
  · rfl
  · decide +kernel
def row244 : Array Cut := #[(0,1,247,247),(0,0,247,247),(0,0,247,247)]
theorem pass244 : (List.range' 244 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 244 e row244[e-244]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row244 244 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 244 e)
  · rfl
  · decide +kernel
def row245 : Array Cut := #[(0,1,247,247),(0,0,247,247)]
theorem pass245 : (List.range' 245 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 245 e row245[e-245]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row245 245 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 245 e)
  · rfl
  · decide +kernel
def row246 : Array Cut := #[(0,1,247,247)]
theorem pass246 : (List.range' 246 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S boxAt 246 e row246[e-246]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row246 246 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 493 S fastBox 246 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order493
