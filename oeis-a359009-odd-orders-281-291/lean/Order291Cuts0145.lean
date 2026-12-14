import Order291RowZip

namespace GeneralOddShell.Order291
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,146,146)]
theorem pass145 : (List.range' 145 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 291 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 291 S fastBox 145 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order291
