import Order295RowZip

namespace GeneralOddShell.Order295
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,148,148),(0,0,148,148),(0,0,148,148)]
theorem pass145 : (List.range' 145 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S fastBox 145 e)
  · rfl
  · decide +kernel
def row146 : Array Cut := #[(0,1,148,148),(0,0,148,148)]
theorem pass146 : (List.range' 146 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S boxAt 146 e row146[e-146]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row146 146 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S fastBox 146 e)
  · rfl
  · decide +kernel
def row147 : Array Cut := #[(0,1,148,148)]
theorem pass147 : (List.range' 147 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S boxAt 147 e row147[e-147]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row147 147 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 295 S fastBox 147 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order295
