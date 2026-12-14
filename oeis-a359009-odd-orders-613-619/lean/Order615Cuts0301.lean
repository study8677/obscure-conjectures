import QuarterGapClosure
import Order615RowZip

namespace GeneralOddShell.Order615
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row301 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass301 : (List.range' 301 7).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 301 e row301[e-301]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row301 301 7 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 301 e)
  · rfl
  · decide +kernel
def row302 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass302 : (List.range' 302 6).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 302 e row302[e-302]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row302 302 6 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 302 e)
  · rfl
  · decide +kernel
def row303 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass303 : (List.range' 303 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 303 e row303[e-303]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row303 303 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 303 e)
  · rfl
  · decide +kernel
def row304 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass304 : (List.range' 304 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 304 e row304[e-304]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row304 304 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 304 e)
  · rfl
  · decide +kernel
def row305 : Array Cut := #[(0,1,308,308),(0,0,308,308),(0,0,308,308)]
theorem pass305 : (List.range' 305 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 305 e row305[e-305]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row305 305 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 305 e)
  · rfl
  · decide +kernel
def row306 : Array Cut := #[(0,1,308,308),(0,0,308,308)]
theorem pass306 : (List.range' 306 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 306 e row306[e-306]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row306 306 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 306 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order615
