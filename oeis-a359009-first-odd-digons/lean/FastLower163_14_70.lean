import FastTree163
import FastQuadraticChunks
namespace A359009.FastLower163_14_70
open Lean.Grind Std Vertices163 FastTree163
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 163 data special 14 70 dataRows=true := by decide +kernel
end A359009.FastLower163_14_70
