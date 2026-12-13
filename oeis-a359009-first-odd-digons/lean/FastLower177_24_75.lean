import FastTree177
import FastQuadraticChunks
namespace A359009.FastLower177_24_75
open Lean.Grind Std Vertices177 FastTree177
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 177 data special 24 75 dataRows=true := by decide +kernel
end A359009.FastLower177_24_75
