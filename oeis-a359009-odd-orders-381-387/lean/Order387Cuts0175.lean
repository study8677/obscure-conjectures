import Order387RowZip

namespace GeneralOddShell.Order387
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row175 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass175 : (List.range' 175 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 175 e row175[e-175]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row175 175 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 175 e)
  · rfl
  · decide +kernel
def row176 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass176 : (List.range' 176 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 176 e row176[e-176]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row176 176 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 176 e)
  · rfl
  · decide +kernel
def row177 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass177 : (List.range' 177 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 177 e row177[e-177]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row177 177 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 177 e)
  · rfl
  · decide +kernel
def row178 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass178 : (List.range' 178 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 178 e row178[e-178]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row178 178 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 178 e)
  · rfl
  · decide +kernel
def row179 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass179 : (List.range' 179 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 179 e row179[e-179]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row179 179 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 179 e)
  · rfl
  · decide +kernel
def row180 : Array Cut := #[(0,1,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194),(0,0,194,194)]
theorem pass180 : (List.range' 180 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S boxAt 180 e row180[e-180]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row180 180 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 387 S fastBox 180 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order387
