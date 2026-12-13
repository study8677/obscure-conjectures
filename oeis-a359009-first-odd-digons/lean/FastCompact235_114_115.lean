import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_114_115
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(230,464),(231,465),(232,466),(233,467),(234,350),(235,350)],[(231,465),(232,466),(233,467),(234,468)],[(232,466),(233,467)]]
theorem count : dataRows.length=3 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 114 115 dataRows=true := by decide +kernel
end A359009.FastCompact235_114_115
