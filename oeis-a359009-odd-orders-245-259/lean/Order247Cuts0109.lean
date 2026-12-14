import Order247FastBox

namespace GeneralOddShell.Order247
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row109 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass109 : (List.range' 109 15).all (fun e=>genericRootCutOK 247 S boxAt 109 e row109[e-109]!) = true := by rw [←splitBoxSound]; decide +kernel
def row110 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass110 : (List.range' 110 14).all (fun e=>genericRootCutOK 247 S boxAt 110 e row110[e-110]!) = true := by rw [←splitBoxSound]; decide +kernel
def row111 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass111 : (List.range' 111 13).all (fun e=>genericRootCutOK 247 S boxAt 111 e row111[e-111]!) = true := by rw [←splitBoxSound]; decide +kernel
def row112 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass112 : (List.range' 112 12).all (fun e=>genericRootCutOK 247 S boxAt 112 e row112[e-112]!) = true := by rw [←splitBoxSound]; decide +kernel
def row113 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass113 : (List.range' 113 11).all (fun e=>genericRootCutOK 247 S boxAt 113 e row113[e-113]!) = true := by rw [←splitBoxSound]; decide +kernel
def row114 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass114 : (List.range' 114 10).all (fun e=>genericRootCutOK 247 S boxAt 114 e row114[e-114]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order247
