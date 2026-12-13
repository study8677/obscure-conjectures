import FastTree159
import FastQuadraticChunks
namespace A359009.FastLower159_12_71
open Lean.Grind Std Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 159 data special 12 71 dataRows=true := by decide +kernel
end A359009.FastLower159_12_71
