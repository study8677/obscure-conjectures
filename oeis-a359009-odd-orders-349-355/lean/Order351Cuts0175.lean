import Order351RowZip

namespace GeneralOddShell.Order351
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row175 : Array Cut := #[(0,1,176,176)]
theorem pass175 : (List.range' 175 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 175 e row175[e-175]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row175 175 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 175 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order351
