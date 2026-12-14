import Order401RowZip

namespace GeneralOddShell.Order401
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,201,201),(0,0,201,201)]
theorem pass199 : (List.range' 199 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,201,201)]
theorem pass200 : (List.range' 200 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 200 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order401
