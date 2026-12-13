import FastTree185
import FastQuadraticChunks
namespace A359009.FastLower185_28_79
open Lean.Grind Std Vertices185 FastTree185
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(133,0),(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 185 data special 28 79 dataRows=true := by decide +kernel
end A359009.FastLower185_28_79
