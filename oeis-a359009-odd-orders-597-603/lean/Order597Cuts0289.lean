import QuarterGapClosure
import Order597RowZip

namespace GeneralOddShell.Order597
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass289 : (List.range' 289 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 289 e)
  · rfl
  · decide +kernel
def row290 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass290 : (List.range' 290 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 290 e row290[e-290]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row290 290 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 290 e)
  · rfl
  · decide +kernel
def row291 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass291 : (List.range' 291 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 291 e row291[e-291]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row291 291 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 291 e)
  · rfl
  · decide +kernel
def row292 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass292 : (List.range' 292 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 292 e row292[e-292]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row292 292 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 292 e)
  · rfl
  · decide +kernel
def row293 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass293 : (List.range' 293 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 293 e row293[e-293]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row293 293 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 293 e)
  · rfl
  · decide +kernel
def row294 : Array Cut := #[(0,1,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299),(0,0,299,299)]
theorem pass294 : (List.range' 294 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S boxAt 294 e row294[e-294]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row294 294 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 597 S fastBox 294 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order597
