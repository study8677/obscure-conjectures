import QuarterGapClosure
import Order425RowZip

namespace GeneralOddShell.Order425
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass199 : (List.range' 199 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass200 : (List.range' 200 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass201 : (List.range' 201 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 201 e)
  · rfl
  · decide +kernel
def row202 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass202 : (List.range' 202 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 202 e row202[e-202]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row202 202 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 202 e)
  · rfl
  · decide +kernel
def row203 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass203 : (List.range' 203 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 203 e row203[e-203]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row203 203 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 203 e)
  · rfl
  · decide +kernel
def row204 : Array Cut := #[(0,1,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213),(0,0,213,213)]
theorem pass204 : (List.range' 204 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S boxAt 204 e row204[e-204]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row204 204 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 425 S fastBox 204 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order425
