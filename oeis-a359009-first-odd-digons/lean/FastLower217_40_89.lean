import FastTree217
import FastQuadraticChunks
namespace A359009.FastLower217_40_89
open Lean.Grind Std Vertices217 FastTree217
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(147,0),(154,0),(157,0),(158,0),(160,375),(165,377),(169,47688)],[(148,0),(155,0),(158,0),(159,0),(161,376),(166,378),(168,47689)],[(149,0),(156,0),(159,0),(160,0),(162,377),(167,376)],[(151,0),(158,0),(160,0),(161,0),(163,378),(166,47686)],[(152,0),(159,0),(161,0),(162,0),(164,379),(165,47687)],[(153,0),(160,0),(162,0),(163,0),(164,47686)],[(154,0),(161,0),(163,0)],[(155,0),(162,0)],[(156,0),(161,0)],[(157,0),(160,0)],[(158,0),(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 217 data special 40 89 dataRows=true := by decide +kernel
end A359009.FastLower217_40_89
