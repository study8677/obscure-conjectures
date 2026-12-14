import Order247FastBox

namespace GeneralOddShell.Order247
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row121 : Array Cut := #[(0,1,124,124),(0,0,124,124),(0,0,124,124)]
theorem pass121 : (List.range' 121 3).all (fun e=>genericRootCutOK 247 S boxAt 121 e row121[e-121]!) = true := by rw [←splitBoxSound]; decide +kernel
def row122 : Array Cut := #[(0,1,124,124),(0,0,124,124)]
theorem pass122 : (List.range' 122 2).all (fun e=>genericRootCutOK 247 S boxAt 122 e row122[e-122]!) = true := by rw [←splitBoxSound]; decide +kernel
def row123 : Array Cut := #[(0,1,124,124)]
theorem pass123 : (List.range' 123 1).all (fun e=>genericRootCutOK 247 S boxAt 123 e row123[e-123]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order247
