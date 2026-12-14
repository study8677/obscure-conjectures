import Order303RowZip

namespace GeneralOddShell.Order303
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row151 : Array Cut := #[(0,1,152,152)]
theorem pass151 : (List.range' 151 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 303 S boxAt 151 e row151[e-151]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row151 151 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 303 S fastBox 151 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order303
