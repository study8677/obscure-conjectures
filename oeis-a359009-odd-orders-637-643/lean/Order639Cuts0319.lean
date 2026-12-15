import QuarterGapClosure
import Order639RowZip

namespace GeneralOddShell.Order639
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,320,320)]
theorem pass319 : (List.range' 319 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 639 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 639 S fastBox 319 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order639
