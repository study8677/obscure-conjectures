import Order271RowZip

namespace GeneralOddShell.Order271
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row133 : Array Cut := #[(0,1,136,136),(0,0,136,136),(0,0,136,136)]
theorem pass133 : (List.range' 133 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S boxAt 133 e row133[e-133]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row133 133 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S fastBox 133 e)
  · rfl
  · decide +kernel
def row134 : Array Cut := #[(0,1,136,136),(0,0,136,136)]
theorem pass134 : (List.range' 134 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S boxAt 134 e row134[e-134]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row134 134 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S fastBox 134 e)
  · rfl
  · decide +kernel
def row135 : Array Cut := #[(0,1,136,136)]
theorem pass135 : (List.range' 135 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S boxAt 135 e row135[e-135]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row135 135 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 271 S fastBox 135 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order271
