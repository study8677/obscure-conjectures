import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_51_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(174,0),(175,0)],[(174,0)],[(173,0)],[(172,0)],[(171,0)],[(170,0)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 51 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_51_112
