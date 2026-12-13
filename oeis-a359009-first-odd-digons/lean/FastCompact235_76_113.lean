import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_76_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(195,424),(199,430)],[(195,425),(198,430)],[(196,426),(197,431)],[(196,427)],[(195,428)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 76 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_76_113
