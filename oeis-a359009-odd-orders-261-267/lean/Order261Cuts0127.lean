import Order261RowZip

namespace GeneralOddShell.Order261
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,131,131),(0,0,131,131),(0,0,131,131),(0,0,131,131)]
theorem pass127 : (List.range' 127 4).all (fun e=>genericRootCutOK 261 S boxAt 127 e row127[e-127]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row127 127 4 (fun e=>genericRootCutOK 261 S fastBox 127 e)
  · rfl
  · decide +kernel
def row128 : Array Cut := #[(0,1,131,131),(0,0,131,131),(0,0,131,131)]
theorem pass128 : (List.range' 128 3).all (fun e=>genericRootCutOK 261 S boxAt 128 e row128[e-128]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row128 128 3 (fun e=>genericRootCutOK 261 S fastBox 128 e)
  · rfl
  · decide +kernel
def row129 : Array Cut := #[(0,1,131,131),(0,0,131,131)]
theorem pass129 : (List.range' 129 2).all (fun e=>genericRootCutOK 261 S boxAt 129 e row129[e-129]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row129 129 2 (fun e=>genericRootCutOK 261 S fastBox 129 e)
  · rfl
  · decide +kernel
def row130 : Array Cut := #[(0,1,131,131)]
theorem pass130 : (List.range' 130 1).all (fun e=>genericRootCutOK 261 S boxAt 130 e row130[e-130]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row130 130 1 (fun e=>genericRootCutOK 261 S fastBox 130 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order261
