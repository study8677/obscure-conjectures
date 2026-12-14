import Order359RowZip

namespace GeneralOddShell.Order359
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass145 : (List.range' 145 35).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 35 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 145 e)
  · rfl
  · decide +kernel
def row146 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass146 : (List.range' 146 34).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 146 e row146[e-146]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row146 146 34 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 146 e)
  · rfl
  · decide +kernel
def row147 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass147 : (List.range' 147 33).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 147 e row147[e-147]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row147 147 33 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 147 e)
  · rfl
  · decide +kernel
def row148 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass148 : (List.range' 148 32).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 148 e row148[e-148]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row148 148 32 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 148 e)
  · rfl
  · decide +kernel
def row149 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass149 : (List.range' 149 31).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 149 e row149[e-149]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row149 149 31 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 149 e)
  · rfl
  · decide +kernel
def row150 : Array Cut := #[(0,1,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180),(0,0,180,180)]
theorem pass150 : (List.range' 150 30).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S boxAt 150 e row150[e-150]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row150 150 30 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 359 S fastBox 150 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order359
