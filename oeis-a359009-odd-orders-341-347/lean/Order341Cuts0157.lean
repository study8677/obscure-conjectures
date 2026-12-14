import Order341RowZip

namespace GeneralOddShell.Order341
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass157 : (List.range' 157 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass158 : (List.range' 158 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 158 e)
  · rfl
  · decide +kernel
def row159 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass159 : (List.range' 159 12).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 159 e row159[e-159]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row159 159 12 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 159 e)
  · rfl
  · decide +kernel
def row160 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass160 : (List.range' 160 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 160 e row160[e-160]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row160 160 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 160 e)
  · rfl
  · decide +kernel
def row161 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass161 : (List.range' 161 10).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 161 e row161[e-161]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row161 161 10 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 161 e)
  · rfl
  · decide +kernel
def row162 : Array Cut := #[(0,1,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171),(0,0,171,171)]
theorem pass162 : (List.range' 162 9).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S boxAt 162 e row162[e-162]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row162 162 9 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 341 S fastBox 162 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order341
