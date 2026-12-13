import FastTree215
import FastQuadraticChunks
namespace A359009.FastLower215_41_99
open Lean.Grind Std Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(157,0),(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 215 data special 41 99 dataRows=true := by decide +kernel
end A359009.FastLower215_41_99
