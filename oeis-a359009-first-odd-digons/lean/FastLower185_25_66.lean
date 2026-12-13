import FastTree185
import FastQuadraticChunks
namespace A359009.FastLower185_25_66
open Lean.Grind Std Vertices185 FastTree185
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(121,0),(130,0),(133,0),(134,0),(136,319),(142,317),(145,34736)],[(122,0),(131,0),(134,0),(135,0),(137,320),(142,319),(144,34736)],[(123,0),(132,0),(135,0),(136,0),(138,321),(143,320)],[(125,0),(134,0),(136,0),(137,0),(139,322),(142,34734)],[(126,0),(135,0),(137,0),(138,0),(140,323),(141,34735)],[(127,0),(136,0),(138,0),(139,0),(140,34734)],[(128,0),(137,0),(139,0)],[(129,0),(138,0)],[(130,0),(137,0)],[(131,0),(136,0)],[(132,0),(135,0)],[(133,0),(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 185 data special 25 66 dataRows=true := by decide +kernel
end A359009.FastLower185_25_66
