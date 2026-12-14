import QuarterGapClosure
import Order573RowZip

namespace GeneralOddShell.Order573
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row283 : Array Cut := #[(0,1,287,287),(0,0,287,287),(0,0,287,287),(0,0,287,287)]
theorem pass283 : (List.range' 283 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S boxAt 283 e row283[e-283]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row283 283 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S fastBox 283 e)
  · rfl
  · decide +kernel
def row284 : Array Cut := #[(0,1,287,287),(0,0,287,287),(0,0,287,287)]
theorem pass284 : (List.range' 284 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S boxAt 284 e row284[e-284]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row284 284 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S fastBox 284 e)
  · rfl
  · decide +kernel
def row285 : Array Cut := #[(0,1,287,287),(0,0,287,287)]
theorem pass285 : (List.range' 285 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S boxAt 285 e row285[e-285]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row285 285 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S fastBox 285 e)
  · rfl
  · decide +kernel
def row286 : Array Cut := #[(0,1,287,287)]
theorem pass286 : (List.range' 286 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S boxAt 286 e row286[e-286]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row286 286 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 573 S fastBox 286 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order573
