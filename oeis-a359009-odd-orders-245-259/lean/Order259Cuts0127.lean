import Order259FastBox

namespace GeneralOddShell.Order259
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,130,130),(0,0,130,130),(0,0,130,130)]
theorem pass127 : (List.range' 127 3).all (fun e=>genericRootCutOK 259 S boxAt 127 e row127[e-127]!) = true := by rw [←splitBoxSound]; decide +kernel
def row128 : Array Cut := #[(0,1,130,130),(0,0,130,130)]
theorem pass128 : (List.range' 128 2).all (fun e=>genericRootCutOK 259 S boxAt 128 e row128[e-128]!) = true := by rw [←splitBoxSound]; decide +kernel
def row129 : Array Cut := #[(0,1,130,130)]
theorem pass129 : (List.range' 129 1).all (fun e=>genericRootCutOK 259 S boxAt 129 e row129[e-129]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order259
