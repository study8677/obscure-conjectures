import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_79_116
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(199,430)],[(198,431)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 79 116 dataRows=true := by decide +kernel
end A359009.FastCompact235_79_116
