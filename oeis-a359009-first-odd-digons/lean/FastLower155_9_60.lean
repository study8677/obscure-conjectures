import FastTree155
import FastQuadraticChunks
namespace A359009.FastLower155_9_60
open Lean.Grind Std Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 155 data special 9 60 dataRows=true := by decide +kernel
end A359009.FastLower155_9_60
