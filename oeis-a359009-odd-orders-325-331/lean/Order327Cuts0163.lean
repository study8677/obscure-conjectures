import Order327RowZip

namespace GeneralOddShell.Order327
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,164,164)]
theorem pass163 : (List.range' 163 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 327 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 327 S fastBox 163 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order327
