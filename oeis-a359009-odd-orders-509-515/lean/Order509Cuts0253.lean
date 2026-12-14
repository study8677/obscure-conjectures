import QuarterGapClosure
import Order509RowZip

namespace GeneralOddShell.Order509
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row253 : Array Cut := #[(0,1,255,255),(0,0,255,255)]
theorem pass253 : (List.range' 253 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 253 e row253[e-253]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row253 253 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 253 e)
  · rfl
  · decide +kernel
def row254 : Array Cut := #[(0,1,255,255)]
theorem pass254 : (List.range' 254 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S boxAt 254 e row254[e-254]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row254 254 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 509 S fastBox 254 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order509
