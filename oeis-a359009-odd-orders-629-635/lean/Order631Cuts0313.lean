import QuarterGapClosure
import Order631RowZip

namespace GeneralOddShell.Order631
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row313 : Array Cut := #[(0,1,316,316),(0,0,316,316),(0,0,316,316)]
theorem pass313 : (List.range' 313 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S boxAt 313 e row313[e-313]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row313 313 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S fastBox 313 e)
  · rfl
  · decide +kernel
def row314 : Array Cut := #[(0,1,316,316),(0,0,316,316)]
theorem pass314 : (List.range' 314 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S boxAt 314 e row314[e-314]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row314 314 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S fastBox 314 e)
  · rfl
  · decide +kernel
def row315 : Array Cut := #[(0,1,316,316)]
theorem pass315 : (List.range' 315 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S boxAt 315 e row315[e-315]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row315 315 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 631 S fastBox 315 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order631
