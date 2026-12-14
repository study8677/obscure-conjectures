import Order393RowZip

namespace GeneralOddShell.Order393
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass193 : (List.range' 193 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,197,197),(0,0,197,197),(0,0,197,197)]
theorem pass194 : (List.range' 194 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 194 e)
  · rfl
  · decide +kernel
def row195 : Array Cut := #[(0,1,197,197),(0,0,197,197)]
theorem pass195 : (List.range' 195 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 195 e row195[e-195]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row195 195 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 195 e)
  · rfl
  · decide +kernel
def row196 : Array Cut := #[(0,1,197,197)]
theorem pass196 : (List.range' 196 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S boxAt 196 e row196[e-196]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row196 196 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 393 S fastBox 196 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order393
