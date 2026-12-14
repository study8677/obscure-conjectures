import Order377RowZip

namespace GeneralOddShell.Order377
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass181 : (List.range' 181 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 181 e)
  · rfl
  · decide +kernel
def row182 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass182 : (List.range' 182 7).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 182 e row182[e-182]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row182 182 7 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 182 e)
  · rfl
  · decide +kernel
def row183 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass183 : (List.range' 183 6).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 183 e row183[e-183]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row183 183 6 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 183 e)
  · rfl
  · decide +kernel
def row184 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass184 : (List.range' 184 5).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 184 e row184[e-184]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row184 184 5 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 184 e)
  · rfl
  · decide +kernel
def row185 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass185 : (List.range' 185 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 185 e row185[e-185]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row185 185 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 185 e)
  · rfl
  · decide +kernel
def row186 : Array Cut := #[(0,1,189,189),(0,0,189,189),(0,0,189,189)]
theorem pass186 : (List.range' 186 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S boxAt 186 e row186[e-186]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row186 186 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 377 S fastBox 186 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order377
