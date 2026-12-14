import Order281RowZip

namespace GeneralOddShell.Order281
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,141,141),(0,0,141,141)]
theorem pass139 : (List.range' 139 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 139 e)
  · rfl
  · decide +kernel
def row140 : Array Cut := #[(0,1,141,141)]
theorem pass140 : (List.range' 140 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 140 e row140[e-140]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row140 140 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 140 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order281
