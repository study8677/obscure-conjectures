import FastTree181
import FastQuadraticChunks
namespace A359009.FastLower181_25_69
open Lean.Grind Std Vertices181 FastTree181
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(123,0),(132,0),(134,0),(135,0),(137,316),(138,33260)],[(124,0),(133,0),(135,0),(136,0),(137,33259)],[(125,0),(134,0),(136,0)],[(126,0),(135,0)],[(127,0),(134,0)],[(128,0),(133,0)],[(129,0),(132,0)],[(130,0),(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)]]
theorem count : dataRows.length=22 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 181 data special 25 69 dataRows=true := by decide +kernel
end A359009.FastLower181_25_69
