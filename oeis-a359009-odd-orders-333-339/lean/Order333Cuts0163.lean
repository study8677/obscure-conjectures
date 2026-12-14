import Order333RowZip

namespace GeneralOddShell.Order333
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,167,167),(0,0,167,167),(0,0,167,167),(0,0,167,167)]
theorem pass163 : (List.range' 163 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,167,167),(0,0,167,167),(0,0,167,167)]
theorem pass164 : (List.range' 164 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S fastBox 164 e)
  · rfl
  · decide +kernel
def row165 : Array Cut := #[(0,1,167,167),(0,0,167,167)]
theorem pass165 : (List.range' 165 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S boxAt 165 e row165[e-165]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row165 165 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S fastBox 165 e)
  · rfl
  · decide +kernel
def row166 : Array Cut := #[(0,1,167,167)]
theorem pass166 : (List.range' 166 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S boxAt 166 e row166[e-166]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row166 166 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 333 S fastBox 166 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order333
