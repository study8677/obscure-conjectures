import Order267RowZip

namespace GeneralOddShell.Order267
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row115 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass115 : (List.range' 115 19).all (fun e=>genericRootCutOK 267 S boxAt 115 e row115[e-115]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row115 115 19 (fun e=>genericRootCutOK 267 S fastBox 115 e)
  · rfl
  · decide +kernel
def row116 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass116 : (List.range' 116 18).all (fun e=>genericRootCutOK 267 S boxAt 116 e row116[e-116]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row116 116 18 (fun e=>genericRootCutOK 267 S fastBox 116 e)
  · rfl
  · decide +kernel
def row117 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass117 : (List.range' 117 17).all (fun e=>genericRootCutOK 267 S boxAt 117 e row117[e-117]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row117 117 17 (fun e=>genericRootCutOK 267 S fastBox 117 e)
  · rfl
  · decide +kernel
def row118 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass118 : (List.range' 118 16).all (fun e=>genericRootCutOK 267 S boxAt 118 e row118[e-118]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row118 118 16 (fun e=>genericRootCutOK 267 S fastBox 118 e)
  · rfl
  · decide +kernel
def row119 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass119 : (List.range' 119 15).all (fun e=>genericRootCutOK 267 S boxAt 119 e row119[e-119]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row119 119 15 (fun e=>genericRootCutOK 267 S fastBox 119 e)
  · rfl
  · decide +kernel
def row120 : Array Cut := #[(0,1,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134),(0,0,134,134)]
theorem pass120 : (List.range' 120 14).all (fun e=>genericRootCutOK 267 S boxAt 120 e row120[e-120]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row120 120 14 (fun e=>genericRootCutOK 267 S fastBox 120 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order267
