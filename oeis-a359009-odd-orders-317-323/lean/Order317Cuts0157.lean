import Order317RowZip

namespace GeneralOddShell.Order317
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,159,159),(0,0,159,159)]
theorem pass157 : (List.range' 157 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 317 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 317 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,159,159)]
theorem pass158 : (List.range' 158 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 317 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 317 S fastBox 158 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order317
