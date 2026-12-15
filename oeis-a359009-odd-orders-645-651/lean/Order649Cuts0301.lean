import QuarterGapClosure
import Order649RowZip

namespace GeneralOddShell.Order649
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row301 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass301 : (List.range' 301 24).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 301 e row301[e-301]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row301 301 24 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 301 e)
  · rfl
  · decide +kernel
def row302 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass302 : (List.range' 302 23).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 302 e row302[e-302]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row302 302 23 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 302 e)
  · rfl
  · decide +kernel
def row303 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass303 : (List.range' 303 22).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 303 e row303[e-303]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row303 303 22 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 303 e)
  · rfl
  · decide +kernel
def row304 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass304 : (List.range' 304 21).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 304 e row304[e-304]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row304 304 21 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 304 e)
  · rfl
  · decide +kernel
def row305 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass305 : (List.range' 305 20).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 305 e row305[e-305]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row305 305 20 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 305 e)
  · rfl
  · decide +kernel
def row306 : Array Cut := #[(0,1,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325),(0,0,325,325)]
theorem pass306 : (List.range' 306 19).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S boxAt 306 e row306[e-306]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row306 306 19 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 649 S fastBox 306 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order649
