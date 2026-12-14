import Order305RowZip

namespace GeneralOddShell.Order305
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row139 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass139 : (List.range' 139 14).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 139 e row139[e-139]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row139 139 14 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 139 e)
  · rfl
  · decide +kernel
def row140 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass140 : (List.range' 140 13).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 140 e row140[e-140]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row140 140 13 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 140 e)
  · rfl
  · decide +kernel
def row141 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass141 : (List.range' 141 12).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 141 e row141[e-141]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row141 141 12 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 141 e)
  · rfl
  · decide +kernel
def row142 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass142 : (List.range' 142 11).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 142 e row142[e-142]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row142 142 11 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 142 e)
  · rfl
  · decide +kernel
def row143 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass143 : (List.range' 143 10).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 143 e row143[e-143]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row143 143 10 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 143 e)
  · rfl
  · decide +kernel
def row144 : Array Cut := #[(0,1,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153),(0,0,153,153)]
theorem pass144 : (List.range' 144 9).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S boxAt 144 e row144[e-144]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row144 144 9 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 305 S fastBox 144 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order305
