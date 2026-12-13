import FastTree183
import FastQuadraticChunks
namespace A359009.FastLower183_24_65
open Lean.Grind Std Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(120,0),(129,0),(132,0),(133,0),(135,316),(141,314),(143,33995)],[(122,0),(131,0),(133,0),(134,0),(136,317),(141,316),(142,33995)],[(123,0),(132,0),(134,0),(135,0),(137,318),(141,320)],[(124,0),(133,0),(135,0),(136,0),(138,319),(140,33993)],[(125,0),(134,0),(136,0),(137,0),(139,320)],[(126,0),(135,0),(137,0),(138,0)],[(127,0),(136,0),(137,0)],[(128,0),(136,0)],[(129,0),(135,0)],[(130,0),(134,0)],[(131,0),(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 183 data special 24 65 dataRows=true := by decide +kernel
end A359009.FastLower183_24_65
