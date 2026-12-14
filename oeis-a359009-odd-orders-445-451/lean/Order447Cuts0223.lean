import QuarterGapClosure
import Order447RowZip

namespace GeneralOddShell.Order447
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row223 : Array Cut := #[(0,1,224,224)]
theorem pass223 : (List.range' 223 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 447 S boxAt 223 e row223[e-223]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row223 223 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 447 S fastBox 223 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order447
