import FastTree211
import FastQuadraticChunks
namespace A359009.FastLower211_39_91
open Lean.Grind Std Vertices211 FastTree211
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(148,0),(155,0),(157,0),(158,0),(160,369)],[(149,0),(156,0),(158,0),(159,0)],[(150,0),(157,0),(158,0)],[(151,0),(157,0)],[(153,0),(156,0)],[(154,0),(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)]]
theorem count : dataRows.length=15 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 211 data special 39 91 dataRows=true := by decide +kernel
end A359009.FastLower211_39_91
