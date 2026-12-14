import Order323RowZip

namespace GeneralOddShell.Order323
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass139 : (List.range' 139 23).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 23 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 139 e)
  · rfl
  · decide +kernel
def row140 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass140 : (List.range' 140 22).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 140 e row140[e-140]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row140 140 22 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 140 e)
  · rfl
  · decide +kernel
def row141 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass141 : (List.range' 141 21).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 141 e row141[e-141]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row141 141 21 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 141 e)
  · rfl
  · decide +kernel
def row142 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass142 : (List.range' 142 20).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 142 e row142[e-142]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row142 142 20 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 142 e)
  · rfl
  · decide +kernel
def row143 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass143 : (List.range' 143 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 143 e row143[e-143]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row143 143 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 143 e)
  · rfl
  · decide +kernel
def row144 : Array Cut := #[(0,1,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162),(0,0,162,162)]
theorem pass144 : (List.range' 144 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S boxAt 144 e row144[e-144]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row144 144 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 323 S fastBox 144 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order323
