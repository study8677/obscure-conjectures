import Order285RowZip

namespace GeneralOddShell.Order285
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,143,143),(0,0,143,143),(0,0,143,143),(0,0,143,143)]
theorem pass139 : (List.range' 139 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S fastBox 139 e)
  · rfl
  · decide +kernel
def row140 : Array Cut := #[(0,1,143,143),(0,0,143,143),(0,0,143,143)]
theorem pass140 : (List.range' 140 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S boxAt 140 e row140[e-140]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row140 140 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S fastBox 140 e)
  · rfl
  · decide +kernel
def row141 : Array Cut := #[(0,1,143,143),(0,0,143,143)]
theorem pass141 : (List.range' 141 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S boxAt 141 e row141[e-141]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row141 141 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S fastBox 141 e)
  · rfl
  · decide +kernel
def row142 : Array Cut := #[(0,1,143,143)]
theorem pass142 : (List.range' 142 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S boxAt 142 e row142[e-142]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row142 142 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 285 S fastBox 142 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order285
