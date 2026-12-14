import Order329RowZip

namespace GeneralOddShell.Order329
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,165,165),(0,0,165,165)]
theorem pass163 : (List.range' 163 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,165,165)]
theorem pass164 : (List.range' 164 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 164 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order329
