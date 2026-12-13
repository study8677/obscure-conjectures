import FastTree183
import FastQuadraticChunks
namespace A359009.FastLower183_25_68
open Lean.Grind Std Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(123,0),(132,0),(134,0),(135,0),(137,318),(141,320)],[(124,0),(133,0),(135,0),(136,0),(138,319),(140,33993)],[(125,0),(134,0),(136,0),(137,0),(139,320)],[(126,0),(135,0),(137,0),(138,0)],[(127,0),(136,0),(137,0)],[(128,0),(136,0)],[(129,0),(135,0)],[(130,0),(134,0)],[(131,0),(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)]]
theorem count : dataRows.length=24 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 183 data special 25 68 dataRows=true := by decide +kernel
end A359009.FastLower183_25_68
