import FastTree155
import FastQuadraticChunks
namespace A359009.FastLower155_6_42
open Lean.Grind Std Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(105,0),(113,0),(114,0),(116,24449),(119,24447),(120,24454)],[(108,0),(114,0),(115,0),(117,24450),(119,24452)],[(109,0),(115,0),(116,0),(118,24451)],[(110,0),(116,0),(117,0)],[(111,0),(116,0)],[(112,0),(115,0)],[(113,0),(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)]]
theorem count : dataRows.length=36 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 155 data special 6 42 dataRows=true := by decide +kernel
end A359009.FastLower155_6_42
