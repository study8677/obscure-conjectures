import Order343RowZip

namespace GeneralOddShell.Order343
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,172,172),(0,0,172,172),(0,0,172,172)]
theorem pass169 : (List.range' 169 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 169 e)
  · rfl
  · decide +kernel
def row170 : Array Cut := #[(0,1,172,172),(0,0,172,172)]
theorem pass170 : (List.range' 170 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 170 e row170[e-170]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row170 170 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 170 e)
  · rfl
  · decide +kernel
def row171 : Array Cut := #[(0,1,172,172)]
theorem pass171 : (List.range' 171 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S boxAt 171 e row171[e-171]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row171 171 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 343 S fastBox 171 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order343
