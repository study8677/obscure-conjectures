import QuarterGapClosure
import Order605RowZip

namespace GeneralOddShell.Order605
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row301 : Array Cut := #[(0,1,303,303),(0,0,303,303)]
theorem pass301 : (List.range' 301 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 301 e row301[e-301]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row301 301 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 301 e)
  · rfl
  · decide +kernel
def row302 : Array Cut := #[(0,1,303,303)]
theorem pass302 : (List.range' 302 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S boxAt 302 e row302[e-302]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row302 302 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 605 S fastBox 302 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order605
