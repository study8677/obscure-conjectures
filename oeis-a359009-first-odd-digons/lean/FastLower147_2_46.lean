import FastTree147
import FastQuadraticChunks
namespace A359009.FastLower147_2_46
open Lean.Grind Std Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)],[(79,0)],[(78,0)],[(77,0)]]
theorem count : dataRows.length=28 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 147 data special 2 46 dataRows=true := by decide +kernel
end A359009.FastLower147_2_46
