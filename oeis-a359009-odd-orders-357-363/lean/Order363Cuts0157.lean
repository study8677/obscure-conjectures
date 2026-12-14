import Order363RowZip

namespace GeneralOddShell.Order363
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row157 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass157 : (List.range' 157 25).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 157 e row157[e-157]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row157 157 25 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 157 e)
  · rfl
  · decide +kernel
def row158 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass158 : (List.range' 158 24).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 158 e row158[e-158]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row158 158 24 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 158 e)
  · rfl
  · decide +kernel
def row159 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass159 : (List.range' 159 23).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 159 e row159[e-159]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row159 159 23 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 159 e)
  · rfl
  · decide +kernel
def row160 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass160 : (List.range' 160 22).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 160 e row160[e-160]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row160 160 22 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 160 e)
  · rfl
  · decide +kernel
def row161 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass161 : (List.range' 161 21).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 161 e row161[e-161]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row161 161 21 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 161 e)
  · rfl
  · decide +kernel
def row162 : Array Cut := #[(0,1,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182),(0,0,182,182)]
theorem pass162 : (List.range' 162 20).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S boxAt 162 e row162[e-162]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row162 162 20 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 363 S fastBox 162 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order363
