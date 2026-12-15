import QuarterGapClosure
import Order651RowZip

namespace GeneralOddShell.Order651
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass307 : (List.range' 307 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 307 e)
  · rfl
  · decide +kernel
def row308 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass308 : (List.range' 308 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 308 e row308[e-308]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row308 308 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 308 e)
  · rfl
  · decide +kernel
def row309 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass309 : (List.range' 309 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 309 e row309[e-309]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row309 309 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 309 e)
  · rfl
  · decide +kernel
def row310 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass310 : (List.range' 310 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 310 e row310[e-310]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row310 310 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 310 e)
  · rfl
  · decide +kernel
def row311 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass311 : (List.range' 311 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 311 e row311[e-311]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row311 311 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 311 e)
  · rfl
  · decide +kernel
def row312 : Array Cut := #[(0,1,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326),(0,0,326,326)]
theorem pass312 : (List.range' 312 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S boxAt 312 e row312[e-312]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row312 312 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 651 S fastBox 312 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order651
