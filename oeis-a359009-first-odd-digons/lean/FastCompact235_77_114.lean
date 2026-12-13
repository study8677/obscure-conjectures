import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_77_114
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(196,426),(199,431)],[(197,427),(198,432)],[(197,428)],[(196,429)]]
theorem count : dataRows.length=4 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 77 114 dataRows=true := by decide +kernel
end A359009.FastCompact235_77_114
