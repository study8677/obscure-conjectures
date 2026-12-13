import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_90_115
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(207,440),(209,442),(211,444)],[(208,441),(210,443)],[(209,442)]]
theorem count : dataRows.length=3 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 90 115 dataRows=true := by decide +kernel
end A359009.FastCompact235_90_115
