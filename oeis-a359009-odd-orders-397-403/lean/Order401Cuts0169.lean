import Order401RowZip

namespace GeneralOddShell.Order401
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass169 : (List.range' 169 32).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 32 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 169 e)
  · rfl
  · decide +kernel
def row170 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass170 : (List.range' 170 31).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 170 e row170[e-170]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row170 170 31 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 170 e)
  · rfl
  · decide +kernel
def row171 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass171 : (List.range' 171 30).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 171 e row171[e-171]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row171 171 30 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 171 e)
  · rfl
  · decide +kernel
def row172 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass172 : (List.range' 172 29).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 172 e row172[e-172]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row172 172 29 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 172 e)
  · rfl
  · decide +kernel
def row173 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass173 : (List.range' 173 28).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 173 e row173[e-173]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row173 173 28 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 173 e)
  · rfl
  · decide +kernel
def row174 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass174 : (List.range' 174 27).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 174 e row174[e-174]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row174 174 27 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 174 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order401
