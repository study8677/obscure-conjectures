import Order241FastBox

namespace GeneralOddShell.Order241
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row109 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass109 : (List.range' 109 12).all (fun e=>genericRootCutOK 241 S boxAt 109 e row109[e-109]!) = true := by rw [←splitBoxSound]; decide +kernel
def row110 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass110 : (List.range' 110 11).all (fun e=>genericRootCutOK 241 S boxAt 110 e row110[e-110]!) = true := by rw [←splitBoxSound]; decide +kernel
def row111 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass111 : (List.range' 111 10).all (fun e=>genericRootCutOK 241 S boxAt 111 e row111[e-111]!) = true := by rw [←splitBoxSound]; decide +kernel
def row112 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass112 : (List.range' 112 9).all (fun e=>genericRootCutOK 241 S boxAt 112 e row112[e-112]!) = true := by rw [←splitBoxSound]; decide +kernel
def row113 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass113 : (List.range' 113 8).all (fun e=>genericRootCutOK 241 S boxAt 113 e row113[e-113]!) = true := by rw [←splitBoxSound]; decide +kernel
def row114 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass114 : (List.range' 114 7).all (fun e=>genericRootCutOK 241 S boxAt 114 e row114[e-114]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order241
