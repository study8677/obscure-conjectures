import FastTree219
import FastQuadraticChunks
namespace A359009.FastLower219_43_106
open Lean.Grind Std Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(157,0)],[(156,0)],[(155,0)],[(154,0)]]
theorem count : dataRows.length=4 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 219 data special 43 106 dataRows=true := by decide +kernel
end A359009.FastLower219_43_106
