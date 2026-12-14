import Order255FastBox

namespace GeneralOddShell.Order255
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row115 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass115 : (List.range' 115 13).all (fun e=>genericRootCutOK 255 S boxAt 115 e row115[e-115]!) = true := by rw [←splitBoxSound]; decide +kernel
def row116 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass116 : (List.range' 116 12).all (fun e=>genericRootCutOK 255 S boxAt 116 e row116[e-116]!) = true := by rw [←splitBoxSound]; decide +kernel
def row117 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass117 : (List.range' 117 11).all (fun e=>genericRootCutOK 255 S boxAt 117 e row117[e-117]!) = true := by rw [←splitBoxSound]; decide +kernel
def row118 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass118 : (List.range' 118 10).all (fun e=>genericRootCutOK 255 S boxAt 118 e row118[e-118]!) = true := by rw [←splitBoxSound]; decide +kernel
def row119 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass119 : (List.range' 119 9).all (fun e=>genericRootCutOK 255 S boxAt 119 e row119[e-119]!) = true := by rw [←splitBoxSound]; decide +kernel
def row120 : Array Cut := #[(0,1,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128),(0,0,128,128)]
theorem pass120 : (List.range' 120 8).all (fun e=>genericRootCutOK 255 S boxAt 120 e row120[e-120]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order255
