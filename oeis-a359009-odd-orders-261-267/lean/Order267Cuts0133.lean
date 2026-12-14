import Order267RowZip

namespace GeneralOddShell.Order267
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row133 : Array Cut := #[(0,1,134,134)]
theorem pass133 : (List.range' 133 1).all (fun e=>genericRootCutOK 267 S boxAt 133 e row133[e-133]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row133 133 1 (fun e=>genericRootCutOK 267 S fastBox 133 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order267
