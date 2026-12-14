import Order281RowZip

namespace GeneralOddShell.Order281
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row109 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass109 : (List.range' 109 32).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 109 e row109[e-109]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row109 109 32 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 109 e)
  · rfl
  · decide +kernel
def row110 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass110 : (List.range' 110 31).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 110 e row110[e-110]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row110 110 31 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 110 e)
  · rfl
  · decide +kernel
def row111 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass111 : (List.range' 111 30).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 111 e row111[e-111]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row111 111 30 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 111 e)
  · rfl
  · decide +kernel
def row112 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass112 : (List.range' 112 29).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 112 e row112[e-112]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row112 112 29 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 112 e)
  · rfl
  · decide +kernel
def row113 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass113 : (List.range' 113 28).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 113 e row113[e-113]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row113 113 28 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 113 e)
  · rfl
  · decide +kernel
def row114 : Array Cut := #[(0,1,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141),(0,0,141,141)]
theorem pass114 : (List.range' 114 27).all (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S boxAt 114 e row114[e-114]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row114 114 27 (fun e=>GeneralOddShell.FastIntervalPilot.quickRootCutOK 281 S fastBox 114 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order281
