import Order353RowZip

namespace GeneralOddShell.Order353
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row175 : Array Cut := #[(0,1,177,177),(0,0,177,177)]
theorem pass175 : (List.range' 175 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 353 S boxAt 175 e row175[e-175]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row175 175 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 353 S fastBox 175 e)
  · rfl
  · decide +kernel
def row176 : Array Cut := #[(0,1,177,177)]
theorem pass176 : (List.range' 176 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 353 S boxAt 176 e row176[e-176]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row176 176 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 353 S fastBox 176 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order353
