import QuarterGapClosure
import Order421RowZip

namespace GeneralOddShell.Order421
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass193 : (List.range' 193 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass194 : (List.range' 194 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 194 e)
  · rfl
  · decide +kernel
def row195 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass195 : (List.range' 195 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 195 e row195[e-195]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row195 195 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 195 e)
  · rfl
  · decide +kernel
def row196 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass196 : (List.range' 196 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 196 e row196[e-196]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row196 196 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 196 e)
  · rfl
  · decide +kernel
def row197 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass197 : (List.range' 197 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 197 e row197[e-197]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row197 197 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 197 e)
  · rfl
  · decide +kernel
def row198 : Array Cut := #[(0,1,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211),(0,0,211,211)]
theorem pass198 : (List.range' 198 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S boxAt 198 e row198[e-198]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row198 198 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 421 S fastBox 198 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order421
