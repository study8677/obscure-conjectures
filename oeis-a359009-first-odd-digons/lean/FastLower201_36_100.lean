import FastTree201
import FastQuadraticChunks
namespace A359009.FastLower201_36_100
open Lean.Grind Std Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(138,0)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 201 data special 36 100 dataRows=true := by decide +kernel
end A359009.FastLower201_36_100
