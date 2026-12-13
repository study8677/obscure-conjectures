import FastTree205
import FastQuadraticChunks
namespace A359009.FastLower205_36_85
open Lean.Grind Std Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(141,0),(149,0),(151,0),(152,0),(154,357),(157,42589)],[(142,0),(150,0),(152,0),(153,0),(155,358),(156,42590)],[(143,0),(151,0),(153,0),(154,0),(155,42589)],[(144,0),(152,0),(154,0)],[(146,0),(153,0)],[(147,0),(152,0)],[(148,0),(151,0)],[(149,0),(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 205 data special 36 85 dataRows=true := by decide +kernel
end A359009.FastLower205_36_85
