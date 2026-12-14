import QuarterGapClosure
import Order409RowZip

namespace GeneralOddShell.Order409
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205)]
theorem pass199 : (List.range' 199 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205)]
theorem pass200 : (List.range' 200 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,205,205),(0,0,205,205),(0,0,205,205),(0,0,205,205)]
theorem pass201 : (List.range' 201 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 201 e)
  · rfl
  · decide +kernel
def row202 : Array Cut := #[(0,1,205,205),(0,0,205,205),(0,0,205,205)]
theorem pass202 : (List.range' 202 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 202 e row202[e-202]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row202 202 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 202 e)
  · rfl
  · decide +kernel
def row203 : Array Cut := #[(0,1,205,205),(0,0,205,205)]
theorem pass203 : (List.range' 203 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 203 e row203[e-203]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row203 203 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 203 e)
  · rfl
  · decide +kernel
def row204 : Array Cut := #[(0,1,205,205)]
theorem pass204 : (List.range' 204 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S boxAt 204 e row204[e-204]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row204 204 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 409 S fastBox 204 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order409
