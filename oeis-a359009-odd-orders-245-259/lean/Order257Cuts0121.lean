import Order257FastBox

namespace GeneralOddShell.Order257
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row121 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass121 : (List.range' 121 8).all (fun e=>genericRootCutOK 257 S boxAt 121 e row121[e-121]!) = true := by rw [←splitBoxSound]; decide +kernel
def row122 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass122 : (List.range' 122 7).all (fun e=>genericRootCutOK 257 S boxAt 122 e row122[e-122]!) = true := by rw [←splitBoxSound]; decide +kernel
def row123 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass123 : (List.range' 123 6).all (fun e=>genericRootCutOK 257 S boxAt 123 e row123[e-123]!) = true := by rw [←splitBoxSound]; decide +kernel
def row124 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass124 : (List.range' 124 5).all (fun e=>genericRootCutOK 257 S boxAt 124 e row124[e-124]!) = true := by rw [←splitBoxSound]; decide +kernel
def row125 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass125 : (List.range' 125 4).all (fun e=>genericRootCutOK 257 S boxAt 125 e row125[e-125]!) = true := by rw [←splitBoxSound]; decide +kernel
def row126 : Array Cut := #[(0,1,129,129),(0,0,129,129),(0,0,129,129)]
theorem pass126 : (List.range' 126 3).all (fun e=>genericRootCutOK 257 S boxAt 126 e row126[e-126]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order257
