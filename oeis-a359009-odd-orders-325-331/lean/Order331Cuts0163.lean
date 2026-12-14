import Order331RowZip

namespace GeneralOddShell.Order331
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,166,166),(0,0,166,166),(0,0,166,166)]
theorem pass163 : (List.range' 163 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,166,166),(0,0,166,166)]
theorem pass164 : (List.range' 164 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S fastBox 164 e)
  · rfl
  · decide +kernel
def row165 : Array Cut := #[(0,1,166,166)]
theorem pass165 : (List.range' 165 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S boxAt 165 e row165[e-165]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row165 165 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 331 S fastBox 165 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order331
