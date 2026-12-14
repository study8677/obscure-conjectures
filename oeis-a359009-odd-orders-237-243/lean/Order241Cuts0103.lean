import Order241FastBox

namespace GeneralOddShell.Order241
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row103 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass103 : (List.range' 103 18).all (fun e=>genericRootCutOK 241 S boxAt 103 e row103[e-103]!) = true := by rw [←splitBoxSound]; decide +kernel
def row104 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass104 : (List.range' 104 17).all (fun e=>genericRootCutOK 241 S boxAt 104 e row104[e-104]!) = true := by rw [←splitBoxSound]; decide +kernel
def row105 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass105 : (List.range' 105 16).all (fun e=>genericRootCutOK 241 S boxAt 105 e row105[e-105]!) = true := by rw [←splitBoxSound]; decide +kernel
def row106 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass106 : (List.range' 106 15).all (fun e=>genericRootCutOK 241 S boxAt 106 e row106[e-106]!) = true := by rw [←splitBoxSound]; decide +kernel
def row107 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass107 : (List.range' 107 14).all (fun e=>genericRootCutOK 241 S boxAt 107 e row107[e-107]!) = true := by rw [←splitBoxSound]; decide +kernel
def row108 : Array Cut := #[(0,1,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121),(0,0,121,121)]
theorem pass108 : (List.range' 108 13).all (fun e=>genericRootCutOK 241 S boxAt 108 e row108[e-108]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order241
