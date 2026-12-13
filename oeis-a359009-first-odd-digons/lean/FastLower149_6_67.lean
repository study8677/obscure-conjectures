import FastTree149
import FastQuadraticChunks
namespace A359009.FastLower149_6_67
open Lean.Grind Std Vertices149 FastTree149
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 149 data special 6 67 dataRows=true := by decide +kernel
end A359009.FastLower149_6_67
