import QuarterGapClosure
import Order641RowZip

namespace GeneralOddShell.Order641
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,321,321),(0,0,321,321)]
theorem pass319 : (List.range' 319 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 641 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 641 S fastBox 319 e)
  · rfl
  · decide +kernel
def row320 : Array Cut := #[(0,1,321,321)]
theorem pass320 : (List.range' 320 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 641 S boxAt 320 e row320[e-320]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row320 320 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 641 S fastBox 320 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order641
