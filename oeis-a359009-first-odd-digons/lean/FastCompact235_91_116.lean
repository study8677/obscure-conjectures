import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_91_116
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(209,442),(211,444)],[(210,443)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 91 116 dataRows=true := by decide +kernel
end A359009.FastCompact235_91_116
