import Order339RowZip

namespace GeneralOddShell.Order339
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,170,170)]
theorem pass169 : (List.range' 169 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 169 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order339
