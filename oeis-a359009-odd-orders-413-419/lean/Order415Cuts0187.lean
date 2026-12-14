import QuarterGapClosure
import Order415RowZip

namespace GeneralOddShell.Order415
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row187 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass187 : (List.range' 187 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 187 e row187[e-187]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row187 187 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 187 e)
  · rfl
  · decide +kernel
def row188 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass188 : (List.range' 188 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 188 e row188[e-188]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row188 188 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 188 e)
  · rfl
  · decide +kernel
def row189 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass189 : (List.range' 189 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 189 e row189[e-189]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row189 189 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 189 e)
  · rfl
  · decide +kernel
def row190 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass190 : (List.range' 190 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 190 e row190[e-190]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row190 190 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 190 e)
  · rfl
  · decide +kernel
def row191 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass191 : (List.range' 191 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 191 e row191[e-191]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row191 191 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 191 e)
  · rfl
  · decide +kernel
def row192 : Array Cut := #[(0,1,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208),(0,0,208,208)]
theorem pass192 : (List.range' 192 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S boxAt 192 e row192[e-192]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row192 192 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 415 S fastBox 192 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order415
