import QuarterGapClosure
import Order461RowZip

namespace GeneralOddShell.Order461
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass199 : (List.range' 199 32).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 32 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass200 : (List.range' 200 31).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 31 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass201 : (List.range' 201 30).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 30 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 201 e)
  · rfl
  · decide +kernel
def row202 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass202 : (List.range' 202 29).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 202 e row202[e-202]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row202 202 29 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 202 e)
  · rfl
  · decide +kernel
def row203 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass203 : (List.range' 203 28).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 203 e row203[e-203]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row203 203 28 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 203 e)
  · rfl
  · decide +kernel
def row204 : Array Cut := #[(0,1,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231),(0,0,231,231)]
theorem pass204 : (List.range' 204 27).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S boxAt 204 e row204[e-204]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row204 204 27 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 461 S fastBox 204 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order461
