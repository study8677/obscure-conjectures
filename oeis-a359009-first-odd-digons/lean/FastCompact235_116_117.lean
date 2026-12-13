import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_116_117
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(234,468),(235,469)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 116 117 dataRows=true := by decide +kernel
end A359009.FastCompact235_116_117
