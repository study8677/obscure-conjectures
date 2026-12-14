import Order309RowZip

namespace GeneralOddShell.Order309
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row151 : Array Cut := #[(0,1,155,155),(0,0,155,155),(0,0,155,155),(0,0,155,155)]
theorem pass151 : (List.range' 151 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S boxAt 151 e row151[e-151]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row151 151 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S fastBox 151 e)
  · rfl
  · decide +kernel
def row152 : Array Cut := #[(0,1,155,155),(0,0,155,155),(0,0,155,155)]
theorem pass152 : (List.range' 152 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S boxAt 152 e row152[e-152]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row152 152 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S fastBox 152 e)
  · rfl
  · decide +kernel
def row153 : Array Cut := #[(0,1,155,155),(0,0,155,155)]
theorem pass153 : (List.range' 153 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S boxAt 153 e row153[e-153]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row153 153 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S fastBox 153 e)
  · rfl
  · decide +kernel
def row154 : Array Cut := #[(0,1,155,155)]
theorem pass154 : (List.range' 154 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S boxAt 154 e row154[e-154]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row154 154 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 309 S fastBox 154 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order309
