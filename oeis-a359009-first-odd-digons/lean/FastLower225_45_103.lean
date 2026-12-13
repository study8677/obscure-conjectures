import FastTree225
import FastQuadraticChunks
namespace A359009.FastLower225_45_103
open Lean.Grind Std Vertices225 FastTree225
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(163,0),(168,0)],[(164,0),(167,0)],[(165,0),(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)]]
theorem count : dataRows.length=10 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 225 data special 45 103 dataRows=true := by decide +kernel
end A359009.FastLower225_45_103
