import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_74_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(192,420),(197,427),(199,432)],[(192,421),(197,427),(198,432)],[(193,422),(197,428)],[(194,423),(196,429)],[(195,424)],[(194,425)],[(193,426)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 74 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_74_111
