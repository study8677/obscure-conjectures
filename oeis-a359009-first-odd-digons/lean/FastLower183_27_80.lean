import FastTree183
import FastQuadraticChunks
namespace A359009.FastLower183_27_80
open Lean.Grind Std Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 183 data special 27 80 dataRows=true := by decide +kernel
end A359009.FastLower183_27_80
