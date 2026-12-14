import Order299RowZip

namespace GeneralOddShell.Order299
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass139 : (List.range' 139 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 139 e)
  · rfl
  · decide +kernel
def row140 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass140 : (List.range' 140 10).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 140 e row140[e-140]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row140 140 10 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 140 e)
  · rfl
  · decide +kernel
def row141 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass141 : (List.range' 141 9).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 141 e row141[e-141]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row141 141 9 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 141 e)
  · rfl
  · decide +kernel
def row142 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass142 : (List.range' 142 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 142 e row142[e-142]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row142 142 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 142 e)
  · rfl
  · decide +kernel
def row143 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass143 : (List.range' 143 7).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 143 e row143[e-143]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row143 143 7 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 143 e)
  · rfl
  · decide +kernel
def row144 : Array Cut := #[(0,1,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150),(0,0,150,150)]
theorem pass144 : (List.range' 144 6).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S boxAt 144 e row144[e-144]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row144 144 6 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 299 S fastBox 144 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order299
