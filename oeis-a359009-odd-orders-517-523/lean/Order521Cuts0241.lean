import QuarterGapClosure
import Order521RowZip

namespace GeneralOddShell.Order521
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row241 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass241 : (List.range' 241 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 241 e row241[e-241]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row241 241 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 241 e)
  · rfl
  · decide +kernel
def row242 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass242 : (List.range' 242 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 242 e row242[e-242]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row242 242 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 242 e)
  · rfl
  · decide +kernel
def row243 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass243 : (List.range' 243 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 243 e row243[e-243]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row243 243 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 243 e)
  · rfl
  · decide +kernel
def row244 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass244 : (List.range' 244 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 244 e row244[e-244]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row244 244 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 244 e)
  · rfl
  · decide +kernel
def row245 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass245 : (List.range' 245 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 245 e row245[e-245]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row245 245 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 245 e)
  · rfl
  · decide +kernel
def row246 : Array Cut := #[(0,1,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261),(0,0,261,261)]
theorem pass246 : (List.range' 246 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S boxAt 246 e row246[e-246]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row246 246 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 521 S fastBox 246 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order521
