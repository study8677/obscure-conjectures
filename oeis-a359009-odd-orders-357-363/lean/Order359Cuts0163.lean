import Order359RowZip

namespace GeneralOddShell.Order359
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass163 : (List.range' 163 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass164 : (List.range' 164 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 164 e)
  · rfl
  · decide +kernel
def row165 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass165 : (List.range' 165 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 165 e row165[e-165]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row165 165 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 165 e)
  · rfl
  · decide +kernel
def row166 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass166 : (List.range' 166 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 166 e row166[e-166]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row166 166 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 166 e)
  · rfl
  · decide +kernel
def row167 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass167 : (List.range' 167 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 167 e row167[e-167]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row167 167 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 167 e)
  · rfl
  · decide +kernel
def row168 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass168 : (List.range' 168 12).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 168 e row168[e-168]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row168 168 12 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 168 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order359
