import Order341RowZip

namespace GeneralOddShell.Order341
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row169 : Array Cut := #[(0,1,171,171),(0,0,171,171)]
theorem pass169 : (List.range' 169 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 169 e row169[e-169]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row169 169 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 169 e)
  · rfl
  · decide +kernel
def row170 : Array Cut := #[(0,1,171,171)]
theorem pass170 : (List.range' 170 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 170 e row170[e-170]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row170 170 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 170 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order341
