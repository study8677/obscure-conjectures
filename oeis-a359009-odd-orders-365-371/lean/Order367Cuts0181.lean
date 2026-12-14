import Order367RowZip

namespace GeneralOddShell.Order367
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,184,184),(0,0,184,184),(0,0,184,184)]
theorem pass181 : (List.range' 181 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S fastBox 181 e)
  · rfl
  · decide +kernel
def row182 : Array Cut := #[(0,1,184,184),(0,0,184,184)]
theorem pass182 : (List.range' 182 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S boxAt 182 e row182[e-182]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row182 182 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S fastBox 182 e)
  · rfl
  · decide +kernel
def row183 : Array Cut := #[(0,1,184,184)]
theorem pass183 : (List.range' 183 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S boxAt 183 e row183[e-183]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row183 183 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 367 S fastBox 183 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order367
