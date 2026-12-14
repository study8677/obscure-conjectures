import Order403RowZip

namespace GeneralOddShell.Order403
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,202,202),(0,0,202,202),(0,0,202,202)]
theorem pass199 : (List.range' 199 3).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 3 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,202,202),(0,0,202,202)]
theorem pass200 : (List.range' 200 2).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 2 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,202,202)]
theorem pass201 : (List.range' 201 1).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 1 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 403 S fastBox 201 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order403
