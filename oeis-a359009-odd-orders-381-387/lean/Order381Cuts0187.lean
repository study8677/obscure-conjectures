import Order381RowZip

namespace GeneralOddShell.Order381
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row187 : Array Cut := #[(0,1,191,191),(0,0,191,191),(0,0,191,191),(0,0,191,191)]
theorem pass187 : (List.range' 187 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S boxAt 187 e row187[e-187]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row187 187 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S fastBox 187 e)
  · rfl
  · decide +kernel
def row188 : Array Cut := #[(0,1,191,191),(0,0,191,191),(0,0,191,191)]
theorem pass188 : (List.range' 188 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S boxAt 188 e row188[e-188]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row188 188 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S fastBox 188 e)
  · rfl
  · decide +kernel
def row189 : Array Cut := #[(0,1,191,191),(0,0,191,191)]
theorem pass189 : (List.range' 189 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S boxAt 189 e row189[e-189]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row189 189 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S fastBox 189 e)
  · rfl
  · decide +kernel
def row190 : Array Cut := #[(0,1,191,191)]
theorem pass190 : (List.range' 190 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S boxAt 190 e row190[e-190]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row190 190 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 381 S fastBox 190 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order381
