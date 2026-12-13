import FastTree153
import FastQuadraticChunks
namespace A359009.FastLower153_7_54
open Lean.Grind Std Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 153 data special 7 54 dataRows=true := by decide +kernel
end A359009.FastLower153_7_54
