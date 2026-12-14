import QuarterGapClosure
import Order615RowZip

namespace GeneralOddShell.Order615
open Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def row307 : Array Cut := #[(0,1,308,308)]
theorem pass307 : (List.range' 307 1).all (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S boxAt 307 e row307[e-307]!) = true := by
  rw [←splitBoxSound]
  apply rowZip_to_range row307 307 1 (fun e=>GeneralOddShell.QuarterGapPilot.quarterRootCutOK 615 S fastBox 307 e)
  · rfl
  · decide +kernel

end GeneralOddShell.Order615
