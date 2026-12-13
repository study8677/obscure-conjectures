import FastTree159
import FastQuadraticChunks
namespace A359009.FastLower159_13_79
open Lean.Grind Std Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(94,0)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 159 data special 13 79 dataRows=true := by decide +kernel
end A359009.FastLower159_13_79
