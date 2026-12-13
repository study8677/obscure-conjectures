import FastTree197
import FastQuadraticChunks
namespace A359009.FastLower197_33_82
open Lean.Grind Std Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(137,0),(145,0),(147,0),(148,0),(149,39351)],[(138,0),(146,0),(148,0)],[(139,0),(147,0)],[(140,0),(146,0)],[(141,0),(145,0)],[(142,0),(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 197 data special 33 82 dataRows=true := by decide +kernel
end A359009.FastLower197_33_82
