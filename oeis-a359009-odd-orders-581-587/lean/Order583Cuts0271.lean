import QuarterGapClosure
import Order583RowZip

namespace GeneralOddShell.Order583
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row271 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass271 : (List.range' 271 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 271 e row271[e-271]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row271 271 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 271 e)
  · rfl
  · decide +kernel
def row272 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass272 : (List.range' 272 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 272 e row272[e-272]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row272 272 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 272 e)
  · rfl
  · decide +kernel
def row273 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass273 : (List.range' 273 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 273 e row273[e-273]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row273 273 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 273 e)
  · rfl
  · decide +kernel
def row274 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass274 : (List.range' 274 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 274 e row274[e-274]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row274 274 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 274 e)
  · rfl
  · decide +kernel
def row275 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass275 : (List.range' 275 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 275 e row275[e-275]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row275 275 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 275 e)
  · rfl
  · decide +kernel
def row276 : Array Cut := #[(0,1,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292),(0,0,292,292)]
theorem pass276 : (List.range' 276 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S boxAt 276 e row276[e-276]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row276 276 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 583 S fastBox 276 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order583
