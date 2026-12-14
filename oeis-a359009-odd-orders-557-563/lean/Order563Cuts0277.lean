import QuarterGapClosure
import Order563RowZip

namespace GeneralOddShell.Order563
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row277 : Array Cut := #[(0,1,282,282),(0,0,282,282),(0,0,282,282),(0,0,282,282),(0,0,282,282)]
theorem pass277 : (List.range' 277 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S boxAt 277 e row277[e-277]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row277 277 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S fastBox 277 e)
  · rfl
  · decide +kernel
def row278 : Array Cut := #[(0,1,282,282),(0,0,282,282),(0,0,282,282),(0,0,282,282)]
theorem pass278 : (List.range' 278 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S boxAt 278 e row278[e-278]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row278 278 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S fastBox 278 e)
  · rfl
  · decide +kernel
def row279 : Array Cut := #[(0,1,282,282),(0,0,282,282),(0,0,282,282)]
theorem pass279 : (List.range' 279 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S boxAt 279 e row279[e-279]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row279 279 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S fastBox 279 e)
  · rfl
  · decide +kernel
def row280 : Array Cut := #[(0,1,282,282),(0,0,282,282)]
theorem pass280 : (List.range' 280 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S boxAt 280 e row280[e-280]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row280 280 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S fastBox 280 e)
  · rfl
  · decide +kernel
def row281 : Array Cut := #[(0,1,282,282)]
theorem pass281 : (List.range' 281 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S boxAt 281 e row281[e-281]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row281 281 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 563 S fastBox 281 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order563
