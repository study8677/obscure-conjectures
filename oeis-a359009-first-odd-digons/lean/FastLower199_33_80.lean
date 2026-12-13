import FastTree199
import FastQuadraticChunks
namespace A359009.FastLower199_33_80
open Lean.Grind Std Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(135,0),(143,0),(146,0),(147,0),(149,346),(153,348)],[(136,0),(144,0),(147,0),(148,0),(150,347),(152,40149)],[(138,0),(146,0),(148,0),(149,0),(151,348)],[(139,0),(147,0),(149,0),(150,0)],[(140,0),(148,0),(149,0)],[(141,0),(148,0)],[(142,0),(147,0)],[(143,0),(146,0)],[(144,0),(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 199 data special 33 80 dataRows=true := by decide +kernel
end A359009.FastLower199_33_80
