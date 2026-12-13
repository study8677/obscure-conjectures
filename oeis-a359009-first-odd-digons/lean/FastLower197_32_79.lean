import FastTree197
import FastQuadraticChunks
namespace A359009.FastLower197_32_79
open Lean.Grind Std Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(134,0),(142,0),(145,0),(146,0),(148,343),(151,39351)],[(135,0),(143,0),(146,0),(147,0),(149,344),(150,39352)],[(136,0),(144,0),(147,0),(148,0),(149,39351)],[(138,0),(146,0),(148,0)],[(139,0),(147,0)],[(140,0),(146,0)],[(141,0),(145,0)],[(142,0),(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 197 data special 32 79 dataRows=true := by decide +kernel
end A359009.FastLower197_32_79
