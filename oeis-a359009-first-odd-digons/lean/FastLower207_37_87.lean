import FastTree207
import FastQuadraticChunks
namespace A359009.FastLower207_37_87
open Lean.Grind Std Vertices207 FastTree207
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(143,0),(151,0),(153,0),(154,0),(156,361),(158,43419)],[(145,0),(152,0),(154,0),(155,0),(157,362)],[(146,0),(153,0),(155,0),(156,0)],[(147,0),(154,0),(155,0)],[(148,0),(154,0)],[(149,0),(153,0)],[(150,0),(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 207 data special 37 87 dataRows=true := by decide +kernel
end A359009.FastLower207_37_87
