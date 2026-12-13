import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_72_109
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(189,416),(195,424),(199,430)],[(190,417),(195,425),(198,430)],[(190,418),(195,425),(197,430)],[(191,419),(196,426)],[(192,420),(195,427)],[(192,421),(194,427)],[(193,422)],[(192,423)],[(191,424)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 72 109 dataRows=true := by decide +kernel
end A359009.FastCompact235_72_109
