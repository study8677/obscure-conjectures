import QuarterGapClosure
import Order417RowZip

namespace GeneralOddShell.Order417
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row199 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass199 : (List.range' 199 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 199 e row199[e-199]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row199 199 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 199 e)
  · rfl
  · decide +kernel
def row200 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass200 : (List.range' 200 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 200 e row200[e-200]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row200 200 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 200 e)
  · rfl
  · decide +kernel
def row201 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass201 : (List.range' 201 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 201 e row201[e-201]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row201 201 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 201 e)
  · rfl
  · decide +kernel
def row202 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass202 : (List.range' 202 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 202 e row202[e-202]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row202 202 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 202 e)
  · rfl
  · decide +kernel
def row203 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass203 : (List.range' 203 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 203 e row203[e-203]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row203 203 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 203 e)
  · rfl
  · decide +kernel
def row204 : Array Cut := #[(0,1,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209),(0,0,209,209)]
theorem pass204 : (List.range' 204 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S boxAt 204 e row204[e-204]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row204 204 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 417 S fastBox 204 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order417
