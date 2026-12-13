import FastTree177
import FastQuadraticChunks
namespace A359009.FastLower177_25_88
open Lean.Grind Std Vertices177 FastTree177
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(115,0)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 177 data special 25 88 dataRows=true := by decide +kernel
end A359009.FastLower177_25_88
