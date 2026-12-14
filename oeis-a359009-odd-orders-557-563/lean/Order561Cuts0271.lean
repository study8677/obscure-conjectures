import QuarterGapClosure
import Order561RowZip

namespace GeneralOddShell.Order561
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row271 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass271 : (List.range' 271 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 271 e row271[e-271]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row271 271 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 271 e)
  · rfl
  · decide +kernel
def row272 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass272 : (List.range' 272 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 272 e row272[e-272]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row272 272 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 272 e)
  · rfl
  · decide +kernel
def row273 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass273 : (List.range' 273 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 273 e row273[e-273]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row273 273 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 273 e)
  · rfl
  · decide +kernel
def row274 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass274 : (List.range' 274 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 274 e row274[e-274]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row274 274 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 274 e)
  · rfl
  · decide +kernel
def row275 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass275 : (List.range' 275 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 275 e row275[e-275]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row275 275 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 275 e)
  · rfl
  · decide +kernel
def row276 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass276 : (List.range' 276 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 276 e row276[e-276]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row276 276 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 276 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order561
