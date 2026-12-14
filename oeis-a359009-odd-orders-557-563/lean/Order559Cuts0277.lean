import QuarterGapClosure
import Order559RowZip

namespace GeneralOddShell.Order559
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row277 : Array Cut := #[(0,1,280,280),(0,0,280,280),(0,0,280,280)]
theorem pass277 : (List.range' 277 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S boxAt 277 e row277[e-277]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row277 277 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S fastBox 277 e)
  · rfl
  · decide +kernel
def row278 : Array Cut := #[(0,1,280,280),(0,0,280,280)]
theorem pass278 : (List.range' 278 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S boxAt 278 e row278[e-278]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row278 278 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S fastBox 278 e)
  · rfl
  · decide +kernel
def row279 : Array Cut := #[(0,1,280,280)]
theorem pass279 : (List.range' 279 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S boxAt 279 e row279[e-279]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row279 279 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 559 S fastBox 279 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order559
