import FastTree149
import FastQuadraticChunks
namespace A359009.FastLower149_1_55
open Lean.Grind Std Vertices149 FastTree149
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)],[(79,0)],[(78,0)],[(77,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 149 data special 1 55 dataRows=true := by decide +kernel
end A359009.FastLower149_1_55
