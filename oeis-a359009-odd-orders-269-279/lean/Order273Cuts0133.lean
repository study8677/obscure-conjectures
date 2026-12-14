import Order273RowZip

namespace GeneralOddShell.Order273
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row133 : Array Cut := #[(0,1,137,137),(0,0,137,137),(0,0,137,137),(0,0,137,137)]
theorem pass133 : (List.range' 133 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S boxAt 133 e row133[e-133]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row133 133 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S fastBox 133 e)
  · rfl
  · decide +kernel
def row134 : Array Cut := #[(0,1,137,137),(0,0,137,137),(0,0,137,137)]
theorem pass134 : (List.range' 134 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S boxAt 134 e row134[e-134]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row134 134 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S fastBox 134 e)
  · rfl
  · decide +kernel
def row135 : Array Cut := #[(0,1,137,137),(0,0,137,137)]
theorem pass135 : (List.range' 135 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S boxAt 135 e row135[e-135]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row135 135 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S fastBox 135 e)
  · rfl
  · decide +kernel
def row136 : Array Cut := #[(0,1,137,137)]
theorem pass136 : (List.range' 136 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S boxAt 136 e row136[e-136]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row136 136 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 273 S fastBox 136 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order273
