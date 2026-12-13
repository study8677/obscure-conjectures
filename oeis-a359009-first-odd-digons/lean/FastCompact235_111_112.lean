import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_111_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(224,458),(225,459),(226,460),(227,461),(228,462),(229,463),(230,464),(231,347),(232,347),(233,347),(234,347),(235,347)],[(225,459),(226,460),(227,461),(228,462),(229,463),(230,464),(231,465),(232,348),(233,348),(234,348)],[(226,460),(227,461),(228,462),(229,463),(230,464),(231,465),(232,466),(233,349)],[(227,461),(228,462),(229,463),(230,464),(231,465),(232,466)],[(228,462),(229,463),(230,464),(231,465)],[(229,463),(230,464)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 111 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_111_112
