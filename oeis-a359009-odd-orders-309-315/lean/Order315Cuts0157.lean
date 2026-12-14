import Order315RowZip

namespace GeneralOddShell.Order315
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,158,158)]
theorem pass157 : (List.range' 157 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 315 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 315 S fastBox 157 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order315
