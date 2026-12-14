import Order257FastBox

namespace GeneralOddShell.Order257
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,129,129),(0,0,129,129)]
theorem pass127 : (List.range' 127 2).all (fun e=>genericRootCutOK 257 S boxAt 127 e row127[e-127]!) = true := by rw [←splitBoxSound]; decide +kernel
def row128 : Array Cut := #[(0,1,129,129)]
theorem pass128 : (List.range' 128 1).all (fun e=>genericRootCutOK 257 S boxAt 128 e row128[e-128]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order257
