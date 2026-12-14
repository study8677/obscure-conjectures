import QuarterGapClosure
import Order461RowZip

namespace GeneralOddShell.Order461
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row223 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass223 : (List.range' 223 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 223 e row223[e-223]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row223 223 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 223 e)
  · rfl
  · decide +kernel
def row224 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass224 : (List.range' 224 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 224 e row224[e-224]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row224 224 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 224 e)
  · rfl
  · decide +kernel
def row225 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass225 : (List.range' 225 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 225 e row225[e-225]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row225 225 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 225 e)
  · rfl
  · decide +kernel
def row226 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass226 : (List.range' 226 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 226 e row226[e-226]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row226 226 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 226 e)
  · rfl
  · decide +kernel
def row227 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass227 : (List.range' 227 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 227 e row227[e-227]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row227 227 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 227 e)
  · rfl
  · decide +kernel
def row228 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass228 : (List.range' 228 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 228 e row228[e-228]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row228 228 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 228 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order461
