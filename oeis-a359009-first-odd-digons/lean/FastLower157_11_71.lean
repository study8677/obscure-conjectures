import FastTree157
import FastQuadraticChunks
namespace A359009.FastLower157_11_71
open Lean.Grind Std Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 157 data special 11 71 dataRows=true := by decide +kernel
end A359009.FastLower157_11_71
