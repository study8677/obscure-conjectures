import QuarterGapClosure
import Order665RowZip

namespace GeneralOddShell.Order665
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass319 : (List.range' 319 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 319 e)
  · rfl
  · decide +kernel
def row320 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass320 : (List.range' 320 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 320 e row320[e-320]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row320 320 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 320 e)
  · rfl
  · decide +kernel
def row321 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass321 : (List.range' 321 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 321 e row321[e-321]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row321 321 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 321 e)
  · rfl
  · decide +kernel
def row322 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass322 : (List.range' 322 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 322 e row322[e-322]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row322 322 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 322 e)
  · rfl
  · decide +kernel
def row323 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass323 : (List.range' 323 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 323 e row323[e-323]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row323 323 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 323 e)
  · rfl
  · decide +kernel
def row324 : Array Cut := #[(0,1,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333),(0,0,333,333)]
theorem pass324 : (List.range' 324 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S boxAt 324 e row324[e-324]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row324 324 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 665 S fastBox 324 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order665
