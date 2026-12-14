import Order401RowZip

namespace GeneralOddShell.Order401
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass193 : (List.range' 193 8).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 8 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass194 : (List.range' 194 7).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 7 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 194 e)
  · rfl
  · decide +kernel
def row195 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass195 : (List.range' 195 6).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 195 e row195[e-195]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row195 195 6 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 195 e)
  · rfl
  · decide +kernel
def row196 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass196 : (List.range' 196 5).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 196 e row196[e-196]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row196 196 5 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 196 e)
  · rfl
  · decide +kernel
def row197 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass197 : (List.range' 197 4).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 197 e row197[e-197]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row197 197 4 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 197 e)
  · rfl
  · decide +kernel
def row198 : Array Cut := #[(0,1,201,201),(0,0,201,201),(0,0,201,201)]
theorem pass198 : (List.range' 198 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S boxAt 198 e row198[e-198]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row198 198 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 401 S fastBox 198 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order401
