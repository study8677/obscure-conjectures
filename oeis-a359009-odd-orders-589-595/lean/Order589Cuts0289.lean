import QuarterGapClosure
import Order589RowZip

namespace GeneralOddShell.Order589
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295)]
theorem pass289 : (List.range' 289 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 289 e)
  · rfl
  · decide +kernel
def row290 : Array Cut := #[(0,1,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295)]
theorem pass290 : (List.range' 290 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 290 e row290[e-290]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row290 290 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 290 e)
  · rfl
  · decide +kernel
def row291 : Array Cut := #[(0,1,295,295),(0,0,295,295),(0,0,295,295),(0,0,295,295)]
theorem pass291 : (List.range' 291 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 291 e row291[e-291]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row291 291 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 291 e)
  · rfl
  · decide +kernel
def row292 : Array Cut := #[(0,1,295,295),(0,0,295,295),(0,0,295,295)]
theorem pass292 : (List.range' 292 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 292 e row292[e-292]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row292 292 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 292 e)
  · rfl
  · decide +kernel
def row293 : Array Cut := #[(0,1,295,295),(0,0,295,295)]
theorem pass293 : (List.range' 293 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 293 e row293[e-293]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row293 293 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 293 e)
  · rfl
  · decide +kernel
def row294 : Array Cut := #[(0,1,295,295)]
theorem pass294 : (List.range' 294 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S boxAt 294 e row294[e-294]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row294 294 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 589 S fastBox 294 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order589
