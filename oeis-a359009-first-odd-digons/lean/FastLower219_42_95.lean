import FastTree219
import FastQuadraticChunks
namespace A359009.FastLower219_42_95
open Lean.Grind Std Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(154,0),(160,0),(162,0),(163,0),(165,382),(167,48564)],[(155,0),(161,0),(163,0),(164,0),(166,383)],[(156,0),(162,0),(164,0),(165,0)],[(157,0),(163,0),(164,0)],[(158,0),(163,0)],[(159,0),(162,0)],[(160,0),(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)]]
theorem count : dataRows.length=15 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 219 data special 42 95 dataRows=true := by decide +kernel
end A359009.FastLower219_42_95
