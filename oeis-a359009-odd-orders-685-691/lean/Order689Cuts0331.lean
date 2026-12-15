import QuarterGapClosure
import Order689RowZip

namespace GeneralOddShell.Order689
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row331 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass331 : (List.range' 331 14).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 331 e row331[e-331]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row331 331 14 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 331 e)
  · rfl
  · decide +kernel
def row332 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass332 : (List.range' 332 13).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 332 e row332[e-332]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row332 332 13 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 332 e)
  · rfl
  · decide +kernel
def row333 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass333 : (List.range' 333 12).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 333 e row333[e-333]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row333 333 12 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 333 e)
  · rfl
  · decide +kernel
def row334 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass334 : (List.range' 334 11).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 334 e row334[e-334]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row334 334 11 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 334 e)
  · rfl
  · decide +kernel
def row335 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass335 : (List.range' 335 10).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 335 e row335[e-335]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row335 335 10 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 335 e)
  · rfl
  · decide +kernel
def row336 : Array Cut := #[(0,1,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345),(0,0,345,345)]
theorem pass336 : (List.range' 336 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S boxAt 336 e row336[e-336]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row336 336 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 689 S fastBox 336 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order689
