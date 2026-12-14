import Order377RowZip

namespace GeneralOddShell.Order377
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row187 : Array Cut := #[(0,1,189,189),(0,0,189,189)]
theorem pass187 : (List.range' 187 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 187 e row187[e-187]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row187 187 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 187 e)
  · rfl
  · decide +kernel
def row188 : Array Cut := #[(0,1,189,189)]
theorem pass188 : (List.range' 188 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 188 e row188[e-188]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row188 188 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 188 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order377
