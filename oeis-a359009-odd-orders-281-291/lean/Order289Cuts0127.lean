import Order289RowZip

namespace GeneralOddShell.Order289
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass127 : (List.range' 127 18).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 127 e row127[e-127]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row127 127 18 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 127 e)
  · rfl
  · decide +kernel
def row128 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass128 : (List.range' 128 17).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 128 e row128[e-128]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row128 128 17 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 128 e)
  · rfl
  · decide +kernel
def row129 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass129 : (List.range' 129 16).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 129 e row129[e-129]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row129 129 16 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 129 e)
  · rfl
  · decide +kernel
def row130 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass130 : (List.range' 130 15).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 130 e row130[e-130]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row130 130 15 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 130 e)
  · rfl
  · decide +kernel
def row131 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass131 : (List.range' 131 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 131 e row131[e-131]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row131 131 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 131 e)
  · rfl
  · decide +kernel
def row132 : Array Cut := #[(0,1,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145),(0,0,145,145)]
theorem pass132 : (List.range' 132 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S boxAt 132 e row132[e-132]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row132 132 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 289 S fastBox 132 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order289
