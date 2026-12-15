import QuarterGapClosure
import Order643RowZip

namespace GeneralOddShell.Order643
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,322,322),(0,0,322,322),(0,0,322,322)]
theorem pass319 : (List.range' 319 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S fastBox 319 e)
  · rfl
  · decide +kernel
def row320 : Array Cut := #[(0,1,322,322),(0,0,322,322)]
theorem pass320 : (List.range' 320 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S boxAt 320 e row320[e-320]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row320 320 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S fastBox 320 e)
  · rfl
  · decide +kernel
def row321 : Array Cut := #[(0,1,322,322)]
theorem pass321 : (List.range' 321 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S boxAt 321 e row321[e-321]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row321 321 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 643 S fastBox 321 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order643
