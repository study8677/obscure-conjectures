import FastTree161
import FastQuadraticChunks
namespace A359009.FastLower161_13_65
open Lean.Grind Std Vertices161 FastTree161
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)]]
theorem count : dataRows.length=16 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 161 data special 13 65 dataRows=true := by decide +kernel
end A359009.FastLower161_13_65
