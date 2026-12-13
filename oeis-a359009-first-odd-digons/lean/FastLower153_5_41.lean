import FastTree153
import FastQuadraticChunks
namespace A359009.FastLower153_5_41
open Lean.Grind Std Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(104,0),(112,0),(113,0),(115,23828),(117,23830),(118,23832)],[(108,0),(113,0),(114,0),(116,23829),(117,23831)],[(109,0),(114,0),(115,0),(116,23830)],[(110,0),(115,0)],[(111,0),(114,0)],[(112,0),(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)]]
theorem count : dataRows.length=36 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 153 data special 5 41 dataRows=true := by decide +kernel
end A359009.FastLower153_5_41
