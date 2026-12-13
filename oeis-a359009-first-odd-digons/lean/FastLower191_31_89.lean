import FastTree191
import FastQuadraticChunks
namespace A359009.FastLower191_31_89
open Lean.Grind Std Vertices191 FastTree191
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 191 data special 31 89 dataRows=true := by decide +kernel
end A359009.FastLower191_31_89
