import QuarterGapClosure
import Order515RowZip

namespace GeneralOddShell.Order515
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row253 : Array Cut := #[(0,1,258,258),(0,0,258,258),(0,0,258,258),(0,0,258,258),(0,0,258,258)]
theorem pass253 : (List.range' 253 5).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S boxAt 253 e row253[e-253]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row253 253 5 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S fastBox 253 e)
  · rfl
  · decide +kernel
def row254 : Array Cut := #[(0,1,258,258),(0,0,258,258),(0,0,258,258),(0,0,258,258)]
theorem pass254 : (List.range' 254 4).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S boxAt 254 e row254[e-254]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row254 254 4 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S fastBox 254 e)
  · rfl
  · decide +kernel
def row255 : Array Cut := #[(0,1,258,258),(0,0,258,258),(0,0,258,258)]
theorem pass255 : (List.range' 255 3).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S boxAt 255 e row255[e-255]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row255 255 3 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S fastBox 255 e)
  · rfl
  · decide +kernel
def row256 : Array Cut := #[(0,1,258,258),(0,0,258,258)]
theorem pass256 : (List.range' 256 2).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S boxAt 256 e row256[e-256]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row256 256 2 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S fastBox 256 e)
  · rfl
  · decide +kernel
def row257 : Array Cut := #[(0,1,258,258)]
theorem pass257 : (List.range' 257 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S boxAt 257 e row257[e-257]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row257 257 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 515 S fastBox 257 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order515
