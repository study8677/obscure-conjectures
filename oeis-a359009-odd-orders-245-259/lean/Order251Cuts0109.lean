import Order251FastBox

namespace GeneralOddShell.Order251
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row109 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass109 : (List.range' 109 17).all (fun e=>genericRootCutOK 251 S boxAt 109 e row109[e-109]!) = true := by rw [←splitBoxSound]; decide +kernel
def row110 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass110 : (List.range' 110 16).all (fun e=>genericRootCutOK 251 S boxAt 110 e row110[e-110]!) = true := by rw [←splitBoxSound]; decide +kernel
def row111 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass111 : (List.range' 111 15).all (fun e=>genericRootCutOK 251 S boxAt 111 e row111[e-111]!) = true := by rw [←splitBoxSound]; decide +kernel
def row112 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass112 : (List.range' 112 14).all (fun e=>genericRootCutOK 251 S boxAt 112 e row112[e-112]!) = true := by rw [←splitBoxSound]; decide +kernel
def row113 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass113 : (List.range' 113 13).all (fun e=>genericRootCutOK 251 S boxAt 113 e row113[e-113]!) = true := by rw [←splitBoxSound]; decide +kernel
def row114 : Array Cut := #[(0,1,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126),(0,0,126,126)]
theorem pass114 : (List.range' 114 12).all (fun e=>genericRootCutOK 251 S boxAt 114 e row114[e-114]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order251
