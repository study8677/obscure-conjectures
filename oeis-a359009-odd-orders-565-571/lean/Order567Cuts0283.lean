import QuarterGapClosure
import Order567RowZip

namespace GeneralOddShell.Order567
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row283 : Array Cut := #[(0,1,284,284)]
theorem pass283 : (List.range' 283 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 567 S boxAt 283 e row283[e-283]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row283 283 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 567 S fastBox 283 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order567
