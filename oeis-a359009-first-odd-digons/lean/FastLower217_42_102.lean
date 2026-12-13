import FastTree217
import FastQuadraticChunks
namespace A359009.FastLower217_42_102
open Lean.Grind Std Vertices217 FastTree217
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 217 data special 42 102 dataRows=true := by decide +kernel
end A359009.FastLower217_42_102
