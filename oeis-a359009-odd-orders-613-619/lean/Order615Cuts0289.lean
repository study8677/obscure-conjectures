import QuarterGapClosure
import Order615RowZip

namespace GeneralOddShell.Order615
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row289 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass289 : (List.range' 289 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 289 e row289[e-289]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row289 289 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 289 e)
  · rfl
  · decide +kernel
def row290 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass290 : (List.range' 290 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 290 e row290[e-290]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row290 290 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 290 e)
  · rfl
  · decide +kernel
def row291 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass291 : (List.range' 291 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 291 e row291[e-291]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row291 291 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 291 e)
  · rfl
  · decide +kernel
def row292 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass292 : (List.range' 292 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 292 e row292[e-292]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row292 292 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 292 e)
  · rfl
  · decide +kernel
def row293 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass293 : (List.range' 293 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 293 e row293[e-293]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row293 293 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 293 e)
  · rfl
  · decide +kernel
def row294 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass294 : (List.range' 294 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 294 e row294[e-294]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row294 294 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 294 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order615
