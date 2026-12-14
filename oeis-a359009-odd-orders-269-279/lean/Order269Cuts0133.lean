import Order269RowZip

namespace GeneralOddShell.Order269
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row133 : Array Cut := #[(0,1,135,135),(0,0,135,135)]
theorem pass133 : (List.range' 133 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 133 e row133[e-133]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row133 133 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 133 e)
  · rfl
  · decide +kernel
def row134 : Array Cut := #[(0,1,135,135)]
theorem pass134 : (List.range' 134 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 134 e row134[e-134]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row134 134 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 134 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order269
