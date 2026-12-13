import FastTree191
import FastQuadraticChunks
namespace A359009.FastLower191_29_73
open Lean.Grind Std Vertices191 FastTree191
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(128,0),(136,0),(139,0),(140,0),(142,331),(147,330),(148,37009)],[(129,0),(137,0),(140,0),(141,0),(143,332),(147,334)],[(130,0),(138,0),(141,0),(142,0),(144,333),(146,37007)],[(131,0),(140,0),(142,0),(143,0),(145,334)],[(132,0),(141,0),(143,0),(144,0)],[(133,0),(142,0),(143,0)],[(134,0),(142,0)],[(135,0),(141,0)],[(136,0),(140,0)],[(137,0),(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 191 data special 29 73 dataRows=true := by decide +kernel
end A359009.FastLower191_29_73
