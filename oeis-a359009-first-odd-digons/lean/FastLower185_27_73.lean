import FastTree185
import FastQuadraticChunks
namespace A359009.FastLower185_27_73
open Lean.Grind Std Vertices185 FastTree185
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(127,0),(136,0),(138,0),(139,0),(140,34734)],[(128,0),(137,0),(139,0)],[(129,0),(138,0)],[(130,0),(137,0)],[(131,0),(136,0)],[(132,0),(135,0)],[(133,0),(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 185 data special 27 73 dataRows=true := by decide +kernel
end A359009.FastLower185_27_73
