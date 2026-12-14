import Order343RowZip

namespace GeneralOddShell.Order343
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row151 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass151 : (List.range' 151 21).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 151 e row151[e-151]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row151 151 21 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 151 e)
  · rfl
  · decide +kernel
def row152 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass152 : (List.range' 152 20).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 152 e row152[e-152]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row152 152 20 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 152 e)
  · rfl
  · decide +kernel
def row153 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass153 : (List.range' 153 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 153 e row153[e-153]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row153 153 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 153 e)
  · rfl
  · decide +kernel
def row154 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass154 : (List.range' 154 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 154 e row154[e-154]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row154 154 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 154 e)
  · rfl
  · decide +kernel
def row155 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass155 : (List.range' 155 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 155 e row155[e-155]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row155 155 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 155 e)
  · rfl
  · decide +kernel
def row156 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass156 : (List.range' 156 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 156 e row156[e-156]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row156 156 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 156 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order343
