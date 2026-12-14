import Order399RowZip

namespace GeneralOddShell.Order399
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,200,200)]
theorem pass199 : (List.range' 199 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 399 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 399 S fastBox 199 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order399
