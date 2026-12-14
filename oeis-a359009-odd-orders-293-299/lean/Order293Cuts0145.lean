import Order293RowZip

namespace GeneralOddShell.Order293
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,147,147),(0,0,147,147)]
theorem pass145 : (List.range' 145 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 293 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 293 S fastBox 145 e)
  · rfl
  · decide +kernel
def row146 : Array Cut := #[(0,1,147,147)]
theorem pass146 : (List.range' 146 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 293 S boxAt 146 e row146[e-146]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row146 146 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 293 S fastBox 146 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order293
