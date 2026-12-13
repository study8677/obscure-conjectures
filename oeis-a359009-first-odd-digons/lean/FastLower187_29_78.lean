import FastTree187
import FastQuadraticChunks
namespace A359009.FastLower187_29_78
open Lean.Grind Std Vertices187 FastTree187
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(132,0),(139,0)],[(133,0),(138,0)],[(134,0),(137,0)],[(135,0),(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)]]
theorem count : dataRows.length=16 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 187 data special 29 78 dataRows=true := by decide +kernel
end A359009.FastLower187_29_78
