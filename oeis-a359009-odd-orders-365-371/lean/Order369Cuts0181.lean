import Order369RowZip

namespace GeneralOddShell.Order369
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,185,185),(0,0,185,185),(0,0,185,185),(0,0,185,185)]
theorem pass181 : (List.range' 181 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S fastBox 181 e)
  · rfl
  · decide +kernel
def row182 : Array Cut := #[(0,1,185,185),(0,0,185,185),(0,0,185,185)]
theorem pass182 : (List.range' 182 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S boxAt 182 e row182[e-182]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row182 182 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S fastBox 182 e)
  · rfl
  · decide +kernel
def row183 : Array Cut := #[(0,1,185,185),(0,0,185,185)]
theorem pass183 : (List.range' 183 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S boxAt 183 e row183[e-183]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row183 183 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S fastBox 183 e)
  · rfl
  · decide +kernel
def row184 : Array Cut := #[(0,1,185,185)]
theorem pass184 : (List.range' 184 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S boxAt 184 e row184[e-184]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row184 184 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 369 S fastBox 184 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order369
