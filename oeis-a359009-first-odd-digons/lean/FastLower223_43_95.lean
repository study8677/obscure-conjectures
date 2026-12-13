import FastTree223
import FastQuadraticChunks
namespace A359009.FastLower223_43_95
open Lean.Grind Std Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(154,0),(161,0),(163,0),(164,0),(166,387),(171,389),(172,50346)],[(155,0),(162,0),(164,0),(165,0),(167,388),(171,390)],[(157,0),(163,0),(165,0),(166,0),(168,389),(170,50343)],[(158,0),(164,0),(166,0),(167,0),(169,390)],[(159,0),(165,0),(167,0),(168,0)],[(160,0),(166,0),(167,0)],[(161,0),(166,0)],[(162,0),(165,0)],[(163,0),(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 223 data special 43 95 dataRows=true := by decide +kernel
end A359009.FastLower223_43_95
