import FastTree223
import FastQuadraticChunks
namespace A359009.FastLower223_44_100
open Lean.Grind Std Vertices223 FastTree223
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(159,0),(165,0),(167,0),(168,0)],[(161,0),(167,0)],[(162,0),(166,0)],[(163,0),(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 223 data special 44 100 dataRows=true := by decide +kernel
end A359009.FastLower223_44_100
