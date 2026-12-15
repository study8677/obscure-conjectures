import QuarterGapClosure
import Order691RowZip

namespace GeneralOddShell.Order691
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row343 : Array Cut := #[(0,1,346,346),(0,0,346,346),(0,0,346,346)]
theorem pass343 : (List.range' 343 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 343 e row343[e-343]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row343 343 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 343 e)
  · rfl
  · decide +kernel
def row344 : Array Cut := #[(0,1,346,346),(0,0,346,346)]
theorem pass344 : (List.range' 344 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 344 e row344[e-344]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row344 344 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 344 e)
  · rfl
  · decide +kernel
def row345 : Array Cut := #[(0,1,346,346)]
theorem pass345 : (List.range' 345 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S boxAt 345 e row345[e-345]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row345 345 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 691 S fastBox 345 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order691
