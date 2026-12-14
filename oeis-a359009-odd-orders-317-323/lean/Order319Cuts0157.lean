import Order319RowZip

namespace GeneralOddShell.Order319
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,160,160),(0,0,160,160),(0,0,160,160)]
theorem pass157 : (List.range' 157 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,160,160),(0,0,160,160)]
theorem pass158 : (List.range' 158 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S fastBox 158 e)
  · rfl
  · decide +kernel
def row159 : Array Cut := #[(0,1,160,160)]
theorem pass159 : (List.range' 159 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S boxAt 159 e row159[e-159]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row159 159 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 319 S fastBox 159 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order319
