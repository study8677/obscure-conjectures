import Order311RowZip

namespace GeneralOddShell.Order311
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row121 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass121 : (List.range' 121 35).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 121 e row121[e-121]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row121 121 35 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 121 e)
  · rfl
  · decide +kernel
def row122 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass122 : (List.range' 122 34).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 122 e row122[e-122]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row122 122 34 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 122 e)
  · rfl
  · decide +kernel
def row123 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass123 : (List.range' 123 33).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 123 e row123[e-123]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row123 123 33 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 123 e)
  · rfl
  · decide +kernel
def row124 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass124 : (List.range' 124 32).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 124 e row124[e-124]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row124 124 32 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 124 e)
  · rfl
  · decide +kernel
def row125 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass125 : (List.range' 125 31).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 125 e row125[e-125]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row125 125 31 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 125 e)
  · rfl
  · decide +kernel
def row126 : Array Cut := #[(0,1,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156),(0,0,156,156)]
theorem pass126 : (List.range' 126 30).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S boxAt 126 e row126[e-126]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row126 126 30 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 311 S fastBox 126 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order311
