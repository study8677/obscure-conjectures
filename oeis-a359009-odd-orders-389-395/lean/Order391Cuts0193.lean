import Order391RowZip

namespace GeneralOddShell.Order391
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,196,196),(0,0,196,196),(0,0,196,196)]
theorem pass193 : (List.range' 193 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,196,196),(0,0,196,196)]
theorem pass194 : (List.range' 194 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S fastBox 194 e)
  · rfl
  · decide +kernel
def row195 : Array Cut := #[(0,1,196,196)]
theorem pass195 : (List.range' 195 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S boxAt 195 e row195[e-195]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row195 195 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 391 S fastBox 195 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order391
