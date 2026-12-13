import FastTree149
import FastQuadraticChunks
namespace A359009.FastLower149_3_39
open Lean.Grind Std Vertices149 FastTree149
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(104,0),(111,0),(113,22610),(114,22612)],[(108,0),(112,0),(113,22611)],[(109,0),(112,0)],[(110,0),(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)],[(79,0)]]
theorem count : dataRows.length=36 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 149 data special 3 39 dataRows=true := by decide +kernel
end A359009.FastLower149_3_39
