import QuarterGapClosure
import Order549RowZip

namespace GeneralOddShell.Order549
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row271 : Array Cut := #[(0,1,275,275),(0,0,275,275),(0,0,275,275),(0,0,275,275)]
theorem pass271 : (List.range' 271 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S boxAt 271 e row271[e-271]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row271 271 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S fastBox 271 e)
  · rfl
  · decide +kernel
def row272 : Array Cut := #[(0,1,275,275),(0,0,275,275),(0,0,275,275)]
theorem pass272 : (List.range' 272 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S boxAt 272 e row272[e-272]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row272 272 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S fastBox 272 e)
  · rfl
  · decide +kernel
def row273 : Array Cut := #[(0,1,275,275),(0,0,275,275)]
theorem pass273 : (List.range' 273 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S boxAt 273 e row273[e-273]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row273 273 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S fastBox 273 e)
  · rfl
  · decide +kernel
def row274 : Array Cut := #[(0,1,275,275)]
theorem pass274 : (List.range' 274 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S boxAt 274 e row274[e-274]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row274 274 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 549 S fastBox 274 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order549
