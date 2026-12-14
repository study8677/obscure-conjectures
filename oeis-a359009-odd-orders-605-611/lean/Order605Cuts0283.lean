import QuarterGapClosure
import Order605RowZip

namespace GeneralOddShell.Order605
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row283 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass283 : (List.range' 283 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 283 e row283[e-283]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row283 283 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 283 e)
  · rfl
  · decide +kernel
def row284 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass284 : (List.range' 284 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 284 e row284[e-284]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row284 284 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 284 e)
  · rfl
  · decide +kernel
def row285 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass285 : (List.range' 285 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 285 e row285[e-285]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row285 285 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 285 e)
  · rfl
  · decide +kernel
def row286 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass286 : (List.range' 286 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 286 e row286[e-286]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row286 286 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 286 e)
  · rfl
  · decide +kernel
def row287 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass287 : (List.range' 287 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 287 e row287[e-287]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row287 287 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 287 e)
  · rfl
  · decide +kernel
def row288 : Array Cut := #[(0,1,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303),(0,0,303,303)]
theorem pass288 : (List.range' 288 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 288 e row288[e-288]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row288 288 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 288 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order605
