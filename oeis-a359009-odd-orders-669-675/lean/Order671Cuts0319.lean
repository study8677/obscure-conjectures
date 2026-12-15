import QuarterGapClosure
import Order671RowZip

namespace GeneralOddShell.Order671
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row319 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass319 : (List.range' 319 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 319 e row319[e-319]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row319 319 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 319 e)
  · rfl
  · decide +kernel
def row320 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass320 : (List.range' 320 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 320 e row320[e-320]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row320 320 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 320 e)
  · rfl
  · decide +kernel
def row321 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass321 : (List.range' 321 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 321 e row321[e-321]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row321 321 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 321 e)
  · rfl
  · decide +kernel
def row322 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass322 : (List.range' 322 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 322 e row322[e-322]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row322 322 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 322 e)
  · rfl
  · decide +kernel
def row323 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass323 : (List.range' 323 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 323 e row323[e-323]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row323 323 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 323 e)
  · rfl
  · decide +kernel
def row324 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass324 : (List.range' 324 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 324 e row324[e-324]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row324 324 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 324 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order671
