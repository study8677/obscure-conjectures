import QuarterGapClosure
import Order555RowZip

namespace GeneralOddShell.Order555
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row277 : Array Cut := #[(0,1,278,278)]
theorem pass277 : (List.range' 277 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 555 S boxAt 277 e row277[e-277]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row277 277 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 555 S fastBox 277 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order555
