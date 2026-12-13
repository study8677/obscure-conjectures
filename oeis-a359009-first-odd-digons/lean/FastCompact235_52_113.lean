import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_52_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(174,0),(175,0)],[(174,0)],[(173,0)],[(172,0)],[(171,0)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 52 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_52_113
