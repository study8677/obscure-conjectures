import Order341RowZip

namespace GeneralOddShell.Order341
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass163 : (List.range' 163 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass164 : (List.range' 164 7).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 7 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 164 e)
  · rfl
  · decide +kernel
def row165 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass165 : (List.range' 165 6).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 165 e row165[e-165]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row165 165 6 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 165 e)
  · rfl
  · decide +kernel
def row166 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass166 : (List.range' 166 5).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 166 e row166[e-166]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row166 166 5 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 166 e)
  · rfl
  · decide +kernel
def row167 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass167 : (List.range' 167 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 167 e row167[e-167]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row167 167 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 167 e)
  · rfl
  · decide +kernel
def row168 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass168 : (List.range' 168 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 168 e row168[e-168]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row168 168 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 168 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order341
