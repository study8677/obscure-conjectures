import FastTree181
import FastQuadraticChunks
namespace A359009.FastLower181_23_64
open Lean.Grind Std Vertices181 FastTree181
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(120,0),(129,0),(131,0),(132,0),(134,313),(139,312),(141,33261)],[(121,0),(130,0),(132,0),(133,0),(135,314),(140,313)],[(122,0),(131,0),(133,0),(134,0),(136,315),(139,33259)],[(123,0),(132,0),(134,0),(135,0),(137,316),(138,33260)],[(124,0),(133,0),(135,0),(136,0),(137,33259)],[(125,0),(134,0),(136,0)],[(126,0),(135,0)],[(127,0),(134,0)],[(128,0),(133,0)],[(129,0),(132,0)],[(130,0),(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 181 data special 23 64 dataRows=true := by decide +kernel
end A359009.FastLower181_23_64
