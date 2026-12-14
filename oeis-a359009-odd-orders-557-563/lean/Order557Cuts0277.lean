import QuarterGapClosure
import Order557RowZip

namespace GeneralOddShell.Order557
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row277 : Array Cut := #[(0,1,279,279),(0,0,279,279)]
theorem pass277 : (List.range' 277 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 557 S boxAt 277 e row277[e-277]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row277 277 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 557 S fastBox 277 e)
  · rfl
  · decide +kernel
def row278 : Array Cut := #[(0,1,279,279)]
theorem pass278 : (List.range' 278 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 557 S boxAt 278 e row278[e-278]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row278 278 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 557 S fastBox 278 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order557
