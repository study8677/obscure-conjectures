import Order393RowZip

namespace GeneralOddShell.Order393
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row181 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass181 : (List.range' 181 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 181 e row181[e-181]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row181 181 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 181 e)
  · rfl
  · decide +kernel
def row182 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass182 : (List.range' 182 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 182 e row182[e-182]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row182 182 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 182 e)
  · rfl
  · decide +kernel
def row183 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass183 : (List.range' 183 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 183 e row183[e-183]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row183 183 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 183 e)
  · rfl
  · decide +kernel
def row184 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass184 : (List.range' 184 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 184 e row184[e-184]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row184 184 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 184 e)
  · rfl
  · decide +kernel
def row185 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass185 : (List.range' 185 12).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 185 e row185[e-185]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row185 185 12 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 185 e)
  · rfl
  · decide +kernel
def row186 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass186 : (List.range' 186 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 186 e row186[e-186]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row186 186 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 186 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order393
