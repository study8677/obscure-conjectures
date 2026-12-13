import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_75_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(193,422),(198,428),(199,433)],[(194,423),(198,429)],[(195,424),(197,430)],[(195,425),(196,430)],[(195,426)],[(194,427)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 75 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_75_112
