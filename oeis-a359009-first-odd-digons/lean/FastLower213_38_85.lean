import FastTree213
import FastQuadraticChunks
namespace A359009.FastLower213_38_85
open Lean.Grind Std Vertices213 FastTree213
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(142,0),(150,0),(153,0),(154,0),(156,367),(162,367),(167,45956)],[(144,0),(151,0),(154,0),(155,0),(157,368),(162,370),(166,45957)],[(145,0),(152,0),(155,0),(156,0),(158,369),(163,371),(165,45958)],[(146,0),(153,0),(156,0),(157,0),(159,370),(164,369)],[(147,0),(155,0),(157,0),(158,0),(160,371),(163,45955)],[(148,0),(156,0),(158,0),(159,0),(161,372),(162,45956)],[(149,0),(157,0),(159,0),(160,0),(161,45955)],[(150,0),(158,0),(160,0)],[(151,0),(159,0)],[(153,0),(158,0)],[(154,0),(157,0)],[(155,0),(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)]]
theorem count : dataRows.length=22 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 213 data special 38 85 dataRows=true := by decide +kernel
end A359009.FastLower213_38_85
