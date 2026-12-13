import FastTree179
import FastQuadraticChunks
namespace A359009.FastLower179_25_75
open Lean.Grind Std Vertices179 FastTree179
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(129,0),(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)]]
theorem count : dataRows.length=15 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 179 data special 25 75 dataRows=true := by decide +kernel
end A359009.FastLower179_25_75
