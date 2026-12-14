import QuarterGapClosure
import Order597RowZip

namespace GeneralOddShell.Order597
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row283 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass283 : (List.range' 283 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 283 e row283[e-283]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row283 283 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 283 e)
  · rfl
  · decide +kernel
def row284 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass284 : (List.range' 284 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 284 e row284[e-284]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row284 284 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 284 e)
  · rfl
  · decide +kernel
def row285 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass285 : (List.range' 285 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 285 e row285[e-285]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row285 285 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 285 e)
  · rfl
  · decide +kernel
def row286 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass286 : (List.range' 286 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 286 e row286[e-286]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row286 286 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 286 e)
  · rfl
  · decide +kernel
def row287 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass287 : (List.range' 287 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 287 e row287[e-287]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row287 287 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 287 e)
  · rfl
  · decide +kernel
def row288 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass288 : (List.range' 288 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 288 e row288[e-288]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row288 288 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 288 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order597
