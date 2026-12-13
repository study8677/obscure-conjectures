import FastTree201
import FastQuadraticChunks
namespace A359009.FastLower201_35_88
open Lean.Grind Std Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(144,0),(149,0)],[(145,0),(148,0)],[(146,0),(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)]]
theorem count : dataRows.length=13 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 201 data special 35 88 dataRows=true := by decide +kernel
end A359009.FastLower201_35_88
