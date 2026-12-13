import FastTree159
import FastQuadraticChunks
namespace A359009.FastLower159_10_55
open Lean.Grind Std Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)]]
theorem count : dataRows.length=25 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 159 data special 10 55 dataRows=true := by decide +kernel
end A359009.FastLower159_10_55
