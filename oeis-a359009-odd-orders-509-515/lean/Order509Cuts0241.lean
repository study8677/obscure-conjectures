import QuarterGapClosure
import Order509RowZip

namespace GeneralOddShell.Order509
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row241 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass241 : (List.range' 241 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 241 e row241[e-241]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row241 241 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 241 e)
  · rfl
  · decide +kernel
def row242 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass242 : (List.range' 242 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 242 e row242[e-242]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row242 242 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 242 e)
  · rfl
  · decide +kernel
def row243 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass243 : (List.range' 243 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 243 e row243[e-243]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row243 243 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 243 e)
  · rfl
  · decide +kernel
def row244 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass244 : (List.range' 244 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 244 e row244[e-244]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row244 244 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 244 e)
  · rfl
  · decide +kernel
def row245 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass245 : (List.range' 245 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 245 e row245[e-245]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row245 245 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 245 e)
  · rfl
  · decide +kernel
def row246 : Array Cut := #[(0,1,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255),(0,0,255,255)]
theorem pass246 : (List.range' 246 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 246 e row246[e-246]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row246 246 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 246 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order509
