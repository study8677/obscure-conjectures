import Order265RowZip

namespace GeneralOddShell.Order265
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row115 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass115 : (List.range' 115 18).all (fun e=>genericRootCutOK 265 S boxAt 115 e row115[e-115]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row115 115 18 (fun e=>genericRootCutOK 265 S fastBox 115 e)
  · rfl
  · decide +kernel
def row116 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass116 : (List.range' 116 17).all (fun e=>genericRootCutOK 265 S boxAt 116 e row116[e-116]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row116 116 17 (fun e=>genericRootCutOK 265 S fastBox 116 e)
  · rfl
  · decide +kernel
def row117 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass117 : (List.range' 117 16).all (fun e=>genericRootCutOK 265 S boxAt 117 e row117[e-117]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row117 117 16 (fun e=>genericRootCutOK 265 S fastBox 117 e)
  · rfl
  · decide +kernel
def row118 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass118 : (List.range' 118 15).all (fun e=>genericRootCutOK 265 S boxAt 118 e row118[e-118]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row118 118 15 (fun e=>genericRootCutOK 265 S fastBox 118 e)
  · rfl
  · decide +kernel
def row119 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass119 : (List.range' 119 14).all (fun e=>genericRootCutOK 265 S boxAt 119 e row119[e-119]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row119 119 14 (fun e=>genericRootCutOK 265 S fastBox 119 e)
  · rfl
  · decide +kernel
def row120 : Array Cut := #[(0,1,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133),(0,0,133,133)]
theorem pass120 : (List.range' 120 13).all (fun e=>genericRootCutOK 265 S boxAt 120 e row120[e-120]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row120 120 13 (fun e=>genericRootCutOK 265 S fastBox 120 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order265
