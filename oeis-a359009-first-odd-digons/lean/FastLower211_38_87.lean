import FastTree211
import FastQuadraticChunks
namespace A359009.FastLower211_38_87
open Lean.Grind Std Vertices211 FastTree211
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(144,0),(151,0),(154,0),(155,0),(157,366),(162,365),(163,45104)],[(145,0),(152,0),(155,0),(156,0),(158,367),(162,369)],[(146,0),(154,0),(156,0),(157,0),(159,368),(161,45102)],[(147,0),(155,0),(157,0),(158,0),(160,369)],[(149,0),(156,0),(158,0),(159,0)],[(150,0),(157,0),(158,0)],[(151,0),(157,0)],[(152,0),(156,0)],[(153,0),(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)]]
theorem count : dataRows.length=19 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 211 data special 38 87 dataRows=true := by decide +kernel
end A359009.FastLower211_38_87
