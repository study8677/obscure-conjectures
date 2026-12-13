import FastTree215
import FastQuadraticChunks
namespace A359009.FastLower215_40_91
open Lean.Grind Std Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(149,0),(156,0),(158,0),(159,0),(161,374),(165,376)],[(150,0),(157,0),(159,0),(160,0),(162,375),(164,46817)],[(151,0),(158,0),(160,0),(161,0),(163,376)],[(152,0),(159,0),(161,0),(162,0)],[(153,0),(160,0),(161,0)],[(154,0),(160,0)],[(156,0),(159,0)],[(157,0),(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 215 data special 40 91 dataRows=true := by decide +kernel
end A359009.FastLower215_40_91
