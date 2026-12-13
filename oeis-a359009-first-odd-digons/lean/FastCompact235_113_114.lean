import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_113_114
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(228,462),(229,463),(230,464),(231,465),(232,466),(233,349),(234,349),(235,349)],[(229,463),(230,464),(231,465),(232,466),(233,467),(234,350)],[(230,464),(231,465),(232,466),(233,467)],[(231,465),(232,466)]]
theorem count : dataRows.length=4 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 113 114 dataRows=true := by decide +kernel
end A359009.FastCompact235_113_114
