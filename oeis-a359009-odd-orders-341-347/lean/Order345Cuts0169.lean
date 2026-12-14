import Order345RowZip

namespace GeneralOddShell.Order345
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,173,173),(0,0,173,173),(0,0,173,173),(0,0,173,173)]
theorem pass169 : (List.range' 169 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S fastBox 169 e)
  · rfl
  · decide +kernel
def row170 : Array Cut := #[(0,1,173,173),(0,0,173,173),(0,0,173,173)]
theorem pass170 : (List.range' 170 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S boxAt 170 e row170[e-170]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row170 170 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S fastBox 170 e)
  · rfl
  · decide +kernel
def row171 : Array Cut := #[(0,1,173,173),(0,0,173,173)]
theorem pass171 : (List.range' 171 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S boxAt 171 e row171[e-171]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row171 171 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S fastBox 171 e)
  · rfl
  · decide +kernel
def row172 : Array Cut := #[(0,1,173,173)]
theorem pass172 : (List.range' 172 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S boxAt 172 e row172[e-172]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row172 172 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 345 S fastBox 172 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order345
