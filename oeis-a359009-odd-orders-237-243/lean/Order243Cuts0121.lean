import Order243FastBox

namespace GeneralOddShell.Order243
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row121 : Array Cut := #[(0,1,122,122)]
theorem pass121 : (List.range' 121 1).all (fun e=>genericRootCutOK 243 S boxAt 121 e row121[e-121]!) = true := by rw [←splitBoxSound]; decide +kernel

end GeneralOddShell.Order243
