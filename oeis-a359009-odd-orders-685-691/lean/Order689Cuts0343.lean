import QuarterGapClosure
import Order689RowZip

namespace GeneralOddShell.Order689
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row343 : Array Cut := #[(0,1,345,345),(0,0,345,345)]
theorem pass343 : (List.range' 343 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 343 e row343[e-343]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row343 343 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 343 e)
  · rfl
  · decide +kernel
def row344 : Array Cut := #[(0,1,345,345)]
theorem pass344 : (List.range' 344 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 344 e row344[e-344]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row344 344 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 344 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order689
