import FastTree147
import FastQuadraticChunks
namespace A359009.FastLower147_5_64
open Lean.Grind Std Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)]]
theorem count : dataRows.length=10 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 147 data special 5 64 dataRows=true := by decide +kernel
end A359009.FastLower147_5_64
