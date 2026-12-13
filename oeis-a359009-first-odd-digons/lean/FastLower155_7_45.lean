import FastTree155
import FastQuadraticChunks
namespace A359009.FastLower155_7_45
open Lean.Grind Std Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(108,0),(115,0),(116,0),(118,24451)],[(109,0),(116,0),(117,0)],[(110,0),(116,0)],[(111,0),(115,0)],[(112,0),(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)]]
theorem count : dataRows.length=33 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 155 data special 7 45 dataRows=true := by decide +kernel
end A359009.FastLower155_7_45
