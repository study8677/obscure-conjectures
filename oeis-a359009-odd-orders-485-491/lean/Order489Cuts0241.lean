import QuarterGapClosure
import Order489RowZip

namespace GeneralOddShell.Order489
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row241 : Array Cut := #[(0,1,245,245),(0,0,245,245),(0,0,245,245),(0,0,245,245)]
theorem pass241 : (List.range' 241 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S boxAt 241 e row241[e-241]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row241 241 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S fastBox 241 e)
  · rfl
  · decide +kernel
def row242 : Array Cut := #[(0,1,245,245),(0,0,245,245),(0,0,245,245)]
theorem pass242 : (List.range' 242 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S boxAt 242 e row242[e-242]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row242 242 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S fastBox 242 e)
  · rfl
  · decide +kernel
def row243 : Array Cut := #[(0,1,245,245),(0,0,245,245)]
theorem pass243 : (List.range' 243 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S boxAt 243 e row243[e-243]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row243 243 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S fastBox 243 e)
  · rfl
  · decide +kernel
def row244 : Array Cut := #[(0,1,245,245)]
theorem pass244 : (List.range' 244 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S boxAt 244 e row244[e-244]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row244 244 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 489 S fastBox 244 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order489
