import QuarterGapClosure
import Order431RowZip

namespace GeneralOddShell.Order431
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass199 : (List.range' 199 17).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 17 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass200 : (List.range' 200 16).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 16 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass201 : (List.range' 201 15).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 15 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 201 e)
  · rfl
  · decide +kernel
def row202 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass202 : (List.range' 202 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 202 e row202[e-202]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row202 202 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 202 e)
  · rfl
  · decide +kernel
def row203 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass203 : (List.range' 203 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 203 e row203[e-203]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row203 203 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 203 e)
  · rfl
  · decide +kernel
def row204 : Array Cut := #[(0,1,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216),(0,0,216,216)]
theorem pass204 : (List.range' 204 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S boxAt 204 e row204[e-204]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row204 204 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 431 S fastBox 204 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order431
