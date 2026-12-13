import FastTree199
import FastQuadraticChunks
namespace A359009.FastLower199_35_98
open Lean.Grind Std Vertices199 FastTree199
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(137,0)],[(136,0)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 199 data special 35 98 dataRows=true := by decide +kernel
end A359009.FastLower199_35_98
