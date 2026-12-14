import Order279RowZip

namespace GeneralOddShell.Order279
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,140,140)]
theorem pass139 : (List.range' 139 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 279 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 279 S fastBox 139 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order279
