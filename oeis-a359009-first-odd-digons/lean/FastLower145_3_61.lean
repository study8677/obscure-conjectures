import FastTree145
import FastQuadraticChunks
namespace A359009.FastLower145_3_61
open Lean.Grind Std Vertices145 FastTree145
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)],[(79,0)],[(78,0)],[(77,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 145 data special 3 61 dataRows=true := by decide +kernel
end A359009.FastLower145_3_61
