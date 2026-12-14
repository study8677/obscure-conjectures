import QuarterGapClosure
import Order427RowZip

namespace GeneralOddShell.Order427
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row193 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass193 : (List.range' 193 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 193 e row193[e-193]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row193 193 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 193 e)
  · rfl
  · decide +kernel
def row194 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass194 : (List.range' 194 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 194 e row194[e-194]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row194 194 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 194 e)
  · rfl
  · decide +kernel
def row195 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass195 : (List.range' 195 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 195 e row195[e-195]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row195 195 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 195 e)
  · rfl
  · decide +kernel
def row196 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass196 : (List.range' 196 18).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 196 e row196[e-196]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row196 196 18 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 196 e)
  · rfl
  · decide +kernel
def row197 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass197 : (List.range' 197 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 197 e row197[e-197]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row197 197 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 197 e)
  · rfl
  · decide +kernel
def row198 : Array Cut := #[(0,1,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214),(0,0,214,214)]
theorem pass198 : (List.range' 198 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S boxAt 198 e row198[e-198]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row198 198 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 427 S fastBox 198 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order427
