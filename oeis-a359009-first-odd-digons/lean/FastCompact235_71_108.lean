import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_71_108
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(188,414),(194,423),(198,429),(199,433)],[(188,415),(194,423),(198,429)],[(189,416),(195,424),(197,430)],[(190,417),(195,425),(196,430)],[(190,418),(195,425)],[(191,419),(194,426)],[(192,420),(193,427)],[(192,421)],[(191,422)],[(190,423)]]
theorem count : dataRows.length=10 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 71 108 dataRows=true := by decide +kernel
end A359009.FastCompact235_71_108
