import FastTree213
import FastQuadraticChunks
namespace A359009.FastLower213_39_89
open Lean.Grind Std Vertices213 FastTree213
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(146,0),(153,0),(156,0),(157,0),(159,370),(164,369)],[(148,0),(155,0),(157,0),(158,0),(160,371),(163,45955)],[(149,0),(156,0),(158,0),(159,0),(161,372),(162,45956)],[(150,0),(157,0),(159,0),(160,0),(161,45955)],[(151,0),(158,0),(160,0)],[(152,0),(159,0)],[(153,0),(158,0)],[(154,0),(157,0)],[(155,0),(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 213 data special 39 89 dataRows=true := by decide +kernel
end A359009.FastLower213_39_89
