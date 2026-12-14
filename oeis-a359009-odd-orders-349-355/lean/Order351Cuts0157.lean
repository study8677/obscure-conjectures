import Order351RowZip

namespace GeneralOddShell.Order351
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass157 : (List.range' 157 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass158 : (List.range' 158 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 158 e)
  · rfl
  · decide +kernel
def row159 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass159 : (List.range' 159 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 159 e row159[e-159]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row159 159 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 159 e)
  · rfl
  · decide +kernel
def row160 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass160 : (List.range' 160 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 160 e row160[e-160]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row160 160 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 160 e)
  · rfl
  · decide +kernel
def row161 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass161 : (List.range' 161 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 161 e row161[e-161]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row161 161 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 161 e)
  · rfl
  · decide +kernel
def row162 : Array Cut := #[(0,1,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176),(0,0,176,176)]
theorem pass162 : (List.range' 162 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S boxAt 162 e row162[e-162]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row162 162 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 351 S fastBox 162 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order351
