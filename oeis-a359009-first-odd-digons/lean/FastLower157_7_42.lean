import FastTree157
import FastQuadraticChunks
namespace A359009.FastLower157_7_42
open Lean.Grind Std Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(101,0),(112,0),(114,0),(117,269),(120,25075),(121,25076),(122,25005),(123,25005)],[(106,0),(114,0),(115,0),(117,25078),(120,25080),(122,25076)],[(108,0),(115,0),(116,0),(118,25079),(121,25078)],[(109,0),(116,0),(117,0),(119,25080),(120,25082)],[(110,0),(117,0),(118,0),(119,25081)],[(111,0),(118,0)],[(112,0),(117,0)],[(113,0),(116,0)],[(114,0),(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)]]
theorem count : dataRows.length=37 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 157 data special 7 42 dataRows=true := by decide +kernel
end A359009.FastLower157_7_42
