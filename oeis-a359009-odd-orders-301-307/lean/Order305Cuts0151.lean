import Order305RowZip

namespace GeneralOddShell.Order305
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row151 : Array Cut := #[(0,1,153,153),(0,0,153,153)]
theorem pass151 : (List.range' 151 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 151 e row151[e-151]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row151 151 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 151 e)
  · rfl
  · decide +kernel
def row152 : Array Cut := #[(0,1,153,153)]
theorem pass152 : (List.range' 152 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 152 e row152[e-152]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row152 152 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 152 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order305
