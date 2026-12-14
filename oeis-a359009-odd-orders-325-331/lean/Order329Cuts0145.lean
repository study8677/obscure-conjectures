import Order329RowZip

namespace GeneralOddShell.Order329
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row145 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass145 : (List.range' 145 20).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 145 e row145[e-145]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row145 145 20 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 145 e)
  · rfl
  · decide +kernel
def row146 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass146 : (List.range' 146 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 146 e row146[e-146]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row146 146 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 146 e)
  · rfl
  · decide +kernel
def row147 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass147 : (List.range' 147 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 147 e row147[e-147]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row147 147 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 147 e)
  · rfl
  · decide +kernel
def row148 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass148 : (List.range' 148 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 148 e row148[e-148]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row148 148 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 148 e)
  · rfl
  · decide +kernel
def row149 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass149 : (List.range' 149 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 149 e row149[e-149]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row149 149 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 149 e)
  · rfl
  · decide +kernel
def row150 : Array Cut := #[(0,1,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165),(0,0,165,165)]
theorem pass150 : (List.range' 150 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S boxAt 150 e row150[e-150]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row150 150 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 329 S fastBox 150 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order329
