import Order297RowZip

namespace GeneralOddShell.Order297
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,149,149),(0,0,149,149),(0,0,149,149),(0,0,149,149)]
theorem pass145 : (List.range' 145 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S fastBox 145 e)
  · rfl
  · decide +kernel
def row146 : Array Cut := #[(0,1,149,149),(0,0,149,149),(0,0,149,149)]
theorem pass146 : (List.range' 146 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S boxAt 146 e row146[e-146]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row146 146 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S fastBox 146 e)
  · rfl
  · decide +kernel
def row147 : Array Cut := #[(0,1,149,149),(0,0,149,149)]
theorem pass147 : (List.range' 147 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S boxAt 147 e row147[e-147]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row147 147 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S fastBox 147 e)
  · rfl
  · decide +kernel
def row148 : Array Cut := #[(0,1,149,149)]
theorem pass148 : (List.range' 148 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S boxAt 148 e row148[e-148]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row148 148 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 297 S fastBox 148 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order297
