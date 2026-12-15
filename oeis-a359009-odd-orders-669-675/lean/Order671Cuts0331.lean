import QuarterGapClosure
import Order671RowZip

namespace GeneralOddShell.Order671
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row331 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass331 : (List.range' 331 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 331 e row331[e-331]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row331 331 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 331 e)
  · rfl
  · decide +kernel
def row332 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass332 : (List.range' 332 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 332 e row332[e-332]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row332 332 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 332 e)
  · rfl
  · decide +kernel
def row333 : Array Cut := #[(0,1,336,336),(0,0,336,336),(0,0,336,336)]
theorem pass333 : (List.range' 333 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 333 e row333[e-333]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row333 333 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 333 e)
  · rfl
  · decide +kernel
def row334 : Array Cut := #[(0,1,336,336),(0,0,336,336)]
theorem pass334 : (List.range' 334 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 334 e row334[e-334]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row334 334 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 334 e)
  · rfl
  · decide +kernel
def row335 : Array Cut := #[(0,1,336,336)]
theorem pass335 : (List.range' 335 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S boxAt 335 e row335[e-335]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row335 335 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 671 S fastBox 335 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order671
