import QuarterGapClosure
import Order691RowZip

namespace GeneralOddShell.Order691
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row337 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass337 : (List.range' 337 9).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 337 e row337[e-337]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row337 337 9 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 337 e)
  · rfl
  · decide +kernel
def row338 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass338 : (List.range' 338 8).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 338 e row338[e-338]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row338 338 8 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 338 e)
  · rfl
  · decide +kernel
def row339 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass339 : (List.range' 339 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 339 e row339[e-339]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row339 339 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 339 e)
  · rfl
  · decide +kernel
def row340 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass340 : (List.range' 340 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 340 e row340[e-340]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row340 340 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 340 e)
  · rfl
  · decide +kernel
def row341 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass341 : (List.range' 341 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 341 e row341[e-341]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row341 341 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 341 e)
  · rfl
  · decide +kernel
def row342 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass342 : (List.range' 342 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 342 e row342[e-342]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row342 342 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 342 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order691
