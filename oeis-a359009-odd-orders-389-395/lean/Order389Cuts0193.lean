import Order389RowZip

namespace GeneralOddShell.Order389
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,195,195),(0,0,195,195)]
theorem pass193 : (List.range' 193 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 389 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 389 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,195,195)]
theorem pass194 : (List.range' 194 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 389 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 389 S fastBox 194 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order389
