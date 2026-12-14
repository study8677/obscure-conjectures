import Order387RowZip

namespace GeneralOddShell.Order387
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,194,194)]
theorem pass193 : (List.range' 193 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 193 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order387
