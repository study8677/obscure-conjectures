import Order245FastBox

namespace GeneralOddShell.Order245
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row121 : Array Cut := #[(0,1,123,123),(0,0,123,123)]
theorem pass121 : (List.range' 121 2).all (fun e=>genericRootCutOK 245 S boxAt 121 e row121[e-121]!) = true := by rw [←splitBoxSound]; decide +kernel
def row122 : Array Cut := #[(0,1,123,123)]
theorem pass122 : (List.range' 122 1).all (fun e=>genericRootCutOK 245 S boxAt 122 e row122[e-122]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order245
