import QuarterGapClosure
import Order661RowZip

namespace GeneralOddShell.Order661
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass319 : (List.range' 319 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 319 e)
  · rfl
  · decide +kernel
def row320 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass320 : (List.range' 320 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 320 e row320[e-320]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row320 320 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 320 e)
  · rfl
  · decide +kernel
def row321 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass321 : (List.range' 321 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 321 e row321[e-321]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row321 321 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 321 e)
  · rfl
  · decide +kernel
def row322 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass322 : (List.range' 322 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 322 e row322[e-322]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row322 322 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 322 e)
  · rfl
  · decide +kernel
def row323 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass323 : (List.range' 323 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 323 e row323[e-323]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row323 323 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 323 e)
  · rfl
  · decide +kernel
def row324 : Array Cut := #[(0,1,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331),(0,0,331,331)]
theorem pass324 : (List.range' 324 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S boxAt 324 e row324[e-324]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row324 324 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 661 S fastBox 324 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order661
