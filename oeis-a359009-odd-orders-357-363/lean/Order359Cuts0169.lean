import Order359RowZip

namespace GeneralOddShell.Order359
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass169 : (List.range' 169 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 169 e)
  · rfl
  · decide +kernel
def row170 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass170 : (List.range' 170 10).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 170 e row170[e-170]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row170 170 10 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 170 e)
  · rfl
  · decide +kernel
def row171 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass171 : (List.range' 171 9).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 171 e row171[e-171]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row171 171 9 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 171 e)
  · rfl
  · decide +kernel
def row172 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass172 : (List.range' 172 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 172 e row172[e-172]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row172 172 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 172 e)
  · rfl
  · decide +kernel
def row173 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass173 : (List.range' 173 7).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 173 e row173[e-173]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row173 173 7 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 173 e)
  · rfl
  · decide +kernel
def row174 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass174 : (List.range' 174 6).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 174 e row174[e-174]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row174 174 6 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 174 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order359
