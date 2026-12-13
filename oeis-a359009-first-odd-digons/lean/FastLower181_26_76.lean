import FastTree181
import FastQuadraticChunks
namespace A359009.FastLower181_26_76
open Lean.Grind Std Vertices181 FastTree181
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(130,0),(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)]]
theorem count : dataRows.length=15 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 181 data special 26 76 dataRows=true := by decide +kernel
end A359009.FastLower181_26_76
