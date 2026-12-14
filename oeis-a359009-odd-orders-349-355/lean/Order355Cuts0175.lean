import Order355RowZip

namespace GeneralOddShell.Order355
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row175 : Array Cut := #[(0,1,178,178),(0,0,178,178),(0,0,178,178)]
theorem pass175 : (List.range' 175 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S boxAt 175 e row175[e-175]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row175 175 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S fastBox 175 e)
  · rfl
  · decide +kernel
def row176 : Array Cut := #[(0,1,178,178),(0,0,178,178)]
theorem pass176 : (List.range' 176 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S boxAt 176 e row176[e-176]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row176 176 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S fastBox 176 e)
  · rfl
  · decide +kernel
def row177 : Array Cut := #[(0,1,178,178)]
theorem pass177 : (List.range' 177 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S boxAt 177 e row177[e-177]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row177 177 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 355 S fastBox 177 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order355
