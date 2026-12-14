import Order365RowZip

namespace GeneralOddShell.Order365
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,183,183),(0,0,183,183)]
theorem pass181 : (List.range' 181 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 365 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 365 S fastBox 181 e)
  · rfl
  · decide +kernel
def row182 : Array Cut := #[(0,1,183,183)]
theorem pass182 : (List.range' 182 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 365 S boxAt 182 e row182[e-182]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row182 182 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 365 S fastBox 182 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order365
