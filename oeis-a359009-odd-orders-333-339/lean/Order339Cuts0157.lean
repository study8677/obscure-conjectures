import Order339RowZip

namespace GeneralOddShell.Order339
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass157 : (List.range' 157 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass158 : (List.range' 158 12).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 12 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 158 e)
  · rfl
  · decide +kernel
def row159 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass159 : (List.range' 159 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 159 e row159[e-159]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row159 159 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 159 e)
  · rfl
  · decide +kernel
def row160 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass160 : (List.range' 160 10).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 160 e row160[e-160]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row160 160 10 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 160 e)
  · rfl
  · decide +kernel
def row161 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass161 : (List.range' 161 9).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 161 e row161[e-161]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row161 161 9 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 161 e)
  · rfl
  · decide +kernel
def row162 : Array Cut := #[(0,1,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170),(0,0,170,170)]
theorem pass162 : (List.range' 162 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S boxAt 162 e row162[e-162]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row162 162 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 339 S fastBox 162 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order339
