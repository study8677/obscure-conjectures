import QuarterGapClosure
import Order623RowZip

namespace GeneralOddShell.Order623
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass307 : (List.range' 307 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 307 e)
  · rfl
  · decide +kernel
def row308 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass308 : (List.range' 308 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 308 e row308[e-308]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row308 308 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 308 e)
  · rfl
  · decide +kernel
def row309 : Array Cut := #[(0,1,312,312),(0,0,312,312),(0,0,312,312)]
theorem pass309 : (List.range' 309 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 309 e row309[e-309]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row309 309 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 309 e)
  · rfl
  · decide +kernel
def row310 : Array Cut := #[(0,1,312,312),(0,0,312,312)]
theorem pass310 : (List.range' 310 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 310 e row310[e-310]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row310 310 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 310 e)
  · rfl
  · decide +kernel
def row311 : Array Cut := #[(0,1,312,312)]
theorem pass311 : (List.range' 311 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S boxAt 311 e row311[e-311]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row311 311 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 623 S fastBox 311 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order623
