import Order245FastBox

namespace GeneralOddShell.Order245
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row109 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass109 : (List.range' 109 14).all (fun e=>genericRootCutOK 245 S boxAt 109 e row109[e-109]!) = true := by rw [←splitBoxSound]; decide +kernel
def row110 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass110 : (List.range' 110 13).all (fun e=>genericRootCutOK 245 S boxAt 110 e row110[e-110]!) = true := by rw [←splitBoxSound]; decide +kernel
def row111 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass111 : (List.range' 111 12).all (fun e=>genericRootCutOK 245 S boxAt 111 e row111[e-111]!) = true := by rw [←splitBoxSound]; decide +kernel
def row112 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass112 : (List.range' 112 11).all (fun e=>genericRootCutOK 245 S boxAt 112 e row112[e-112]!) = true := by rw [←splitBoxSound]; decide +kernel
def row113 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass113 : (List.range' 113 10).all (fun e=>genericRootCutOK 245 S boxAt 113 e row113[e-113]!) = true := by rw [←splitBoxSound]; decide +kernel
def row114 : Array Cut := #[(0,1,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123),(0,0,123,123)]
theorem pass114 : (List.range' 114 9).all (fun e=>genericRootCutOK 245 S boxAt 114 e row114[e-114]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order245
