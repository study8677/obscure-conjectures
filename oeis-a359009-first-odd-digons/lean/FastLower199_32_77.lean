import FastTree199
import FastQuadraticChunks
namespace A359009.FastLower199_32_77
open Lean.Grind Std Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(133,0),(141,0),(144,0),(145,0),(147,344),(153,343),(155,40151)],[(134,0),(142,0),(145,0),(146,0),(148,345),(153,344),(154,40151)],[(135,0),(143,0),(146,0),(147,0),(149,346),(153,348)],[(136,0),(144,0),(147,0),(148,0),(150,347),(152,40149)],[(137,0),(145,0),(148,0),(149,0),(151,348)],[(138,0),(147,0),(149,0),(150,0)],[(139,0),(148,0),(149,0)],[(140,0),(148,0)],[(142,0),(147,0)],[(143,0),(146,0)],[(144,0),(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 199 data special 32 77 dataRows=true := by decide +kernel
end A359009.FastLower199_32_77
