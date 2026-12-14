import Order269RowZip

namespace GeneralOddShell.Order269
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row103 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass103 : (List.range' 103 32).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 103 e row103[e-103]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row103 103 32 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 103 e)
  · rfl
  · decide +kernel
def row104 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass104 : (List.range' 104 31).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 104 e row104[e-104]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row104 104 31 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 104 e)
  · rfl
  · decide +kernel
def row105 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass105 : (List.range' 105 30).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 105 e row105[e-105]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row105 105 30 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 105 e)
  · rfl
  · decide +kernel
def row106 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass106 : (List.range' 106 29).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 106 e row106[e-106]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row106 106 29 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 106 e)
  · rfl
  · decide +kernel
def row107 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass107 : (List.range' 107 28).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 107 e row107[e-107]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row107 107 28 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 107 e)
  · rfl
  · decide +kernel
def row108 : Array Cut := #[(0,1,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135),(0,0,135,135)]
theorem pass108 : (List.range' 108 27).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S boxAt 108 e row108[e-108]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row108 108 27 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 269 S fastBox 108 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order269
