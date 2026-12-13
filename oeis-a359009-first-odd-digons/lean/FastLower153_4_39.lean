import FastTree153
import FastQuadraticChunks
namespace A359009.FastLower153_4_39
open Lean.Grind Std Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(99,0),(111,0),(112,0),(114,23827),(116,23829),(118,23754),(119,23754)],[(103,0),(112,0),(113,0),(115,23828),(117,23827),(118,23755)],[(109,0),(114,0),(116,23829),(117,23831)],[(110,0),(115,0),(116,23830)],[(111,0),(115,0)],[(112,0),(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)]]
theorem count : dataRows.length=38 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 153 data special 4 39 dataRows=true := by decide +kernel
end A359009.FastLower153_4_39
