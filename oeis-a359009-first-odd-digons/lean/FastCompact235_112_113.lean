import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_112_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(226,460),(227,461),(228,462),(229,463),(230,464),(231,465),(232,348),(233,348),(234,348),(235,348)],[(227,461),(228,462),(229,463),(230,464),(231,465),(232,466),(233,349),(234,349)],[(228,462),(229,463),(230,464),(231,465),(232,466),(233,467)],[(229,463),(230,464),(231,465),(232,466)],[(230,464),(231,465)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 112 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_112_113
