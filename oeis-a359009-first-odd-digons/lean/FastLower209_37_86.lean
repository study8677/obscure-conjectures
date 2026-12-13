import FastTree209
import FastQuadraticChunks
namespace A359009.FastLower209_37_86
open Lean.Grind Std Vertices209 FastTree209
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(143,0),(150,0),(153,0),(154,0),(156,363),(161,362)],[(144,0),(152,0),(154,0),(155,0),(157,364),(160,44256)],[(145,0),(153,0),(155,0),(156,0),(158,365),(159,44257)],[(146,0),(154,0),(156,0),(157,0),(158,44256)],[(147,0),(155,0),(157,0)],[(149,0),(156,0)],[(150,0),(155,0)],[(151,0),(154,0)],[(152,0),(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)]]
theorem count : dataRows.length=19 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 209 data special 37 86 dataRows=true := by decide +kernel
end A359009.FastLower209_37_86
