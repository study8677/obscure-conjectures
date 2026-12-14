import QuarterGapClosure
import Order561RowZip

namespace GeneralOddShell.Order561
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row277 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass277 : (List.range' 277 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 277 e row277[e-277]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row277 277 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 277 e)
  · rfl
  · decide +kernel
def row278 : Array Cut := #[(0,1,281,281),(0,0,281,281),(0,0,281,281)]
theorem pass278 : (List.range' 278 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 278 e row278[e-278]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row278 278 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 278 e)
  · rfl
  · decide +kernel
def row279 : Array Cut := #[(0,1,281,281),(0,0,281,281)]
theorem pass279 : (List.range' 279 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 279 e row279[e-279]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row279 279 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 279 e)
  · rfl
  · decide +kernel
def row280 : Array Cut := #[(0,1,281,281)]
theorem pass280 : (List.range' 280 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S boxAt 280 e row280[e-280]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row280 280 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 561 S fastBox 280 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order561
