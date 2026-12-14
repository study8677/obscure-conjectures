import Order335RowZip

namespace GeneralOddShell.Order335
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row163 : Array Cut := #[(0,1,168,168),(0,0,168,168),(0,0,168,168),(0,0,168,168),(0,0,168,168)]
theorem pass163 : (List.range' 163 5).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S boxAt 163 e row163[e-163]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row163 163 5 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S fastBox 163 e)
  · rfl
  · decide +kernel
def row164 : Array Cut := #[(0,1,168,168),(0,0,168,168),(0,0,168,168),(0,0,168,168)]
theorem pass164 : (List.range' 164 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S boxAt 164 e row164[e-164]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row164 164 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S fastBox 164 e)
  · rfl
  · decide +kernel
def row165 : Array Cut := #[(0,1,168,168),(0,0,168,168),(0,0,168,168)]
theorem pass165 : (List.range' 165 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S boxAt 165 e row165[e-165]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row165 165 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S fastBox 165 e)
  · rfl
  · decide +kernel
def row166 : Array Cut := #[(0,1,168,168),(0,0,168,168)]
theorem pass166 : (List.range' 166 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S boxAt 166 e row166[e-166]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row166 166 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S fastBox 166 e)
  · rfl
  · decide +kernel
def row167 : Array Cut := #[(0,1,168,168)]
theorem pass167 : (List.range' 167 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S boxAt 167 e row167[e-167]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row167 167 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 335 S fastBox 167 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order335
