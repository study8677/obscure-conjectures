import Order375RowZip

namespace GeneralOddShell.Order375
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row187 : Array Cut := #[(0,1,188,188)]
theorem pass187 : (List.range' 187 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 375 S boxAt 187 e row187[e-187]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row187 187 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 375 S fastBox 187 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order375
