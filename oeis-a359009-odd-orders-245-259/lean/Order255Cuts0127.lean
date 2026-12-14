import Order255FastBox

namespace GeneralOddShell.Order255
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row127 : Array Cut := #[(0,1,128,128)]
theorem pass127 : (List.range' 127 1).all (fun e=>genericRootCutOK 255 S boxAt 127 e row127[e-127]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order255
