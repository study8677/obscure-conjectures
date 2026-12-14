import QuarterGapClosure
import Order607RowZip

namespace GeneralOddShell.Order607
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row301 : Array Cut := #[(0,1,304,304),(0,0,304,304),(0,0,304,304)]
theorem pass301 : (List.range' 301 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S boxAt 301 e row301[e-301]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row301 301 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S fastBox 301 e)
  · rfl
  · decide +kernel
def row302 : Array Cut := #[(0,1,304,304),(0,0,304,304)]
theorem pass302 : (List.range' 302 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S boxAt 302 e row302[e-302]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row302 302 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S fastBox 302 e)
  · rfl
  · decide +kernel
def row303 : Array Cut := #[(0,1,304,304)]
theorem pass303 : (List.range' 303 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S boxAt 303 e row303[e-303]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row303 303 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 607 S fastBox 303 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order607
