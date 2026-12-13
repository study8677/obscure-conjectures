import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_110_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(222,456),(223,457),(224,458),(225,459),(226,460),(227,461),(228,462),(229,463),(230,346),(231,346),(232,346),(233,346),(234,346),(235,346)],[(223,457),(224,458),(225,459),(226,460),(227,461),(228,462),(229,463),(230,464),(231,347),(232,347),(233,347),(234,347)],[(224,458),(225,459),(226,460),(227,461),(228,462),(229,463),(230,464),(231,465),(232,348),(233,348)],[(225,459),(226,460),(227,461),(228,462),(229,463),(230,464),(231,465),(232,466)],[(226,460),(227,461),(228,462),(229,463),(230,464),(231,465)],[(227,461),(228,462),(229,463),(230,464)],[(228,462),(229,463)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 110 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_110_111
