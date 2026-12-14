import Order363RowZip

namespace GeneralOddShell.Order363
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,182,182)]
theorem pass181 : (List.range' 181 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 181 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order363
