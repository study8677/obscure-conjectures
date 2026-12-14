import Order301RowZip

namespace GeneralOddShell.Order301
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass127 : (List.range' 127 24).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 127 e row127[e-127]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row127 127 24 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 127 e)
  · rfl
  · decide +kernel
def row128 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass128 : (List.range' 128 23).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 128 e row128[e-128]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row128 128 23 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 128 e)
  · rfl
  · decide +kernel
def row129 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass129 : (List.range' 129 22).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 129 e row129[e-129]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row129 129 22 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 129 e)
  · rfl
  · decide +kernel
def row130 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass130 : (List.range' 130 21).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 130 e row130[e-130]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row130 130 21 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 130 e)
  · rfl
  · decide +kernel
def row131 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass131 : (List.range' 131 20).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 131 e row131[e-131]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row131 131 20 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 131 e)
  · rfl
  · decide +kernel
def row132 : Array Cut := #[(0,1,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151),(0,0,151,151)]
theorem pass132 : (List.range' 132 19).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S boxAt 132 e row132[e-132]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row132 132 19 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 301 S fastBox 132 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order301
