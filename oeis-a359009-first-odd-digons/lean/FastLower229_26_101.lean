import FastTree229
import FastBoolChunks
namespace A359009.FastLower229_26_101
open Lean.Grind Std Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastBoolChunks.checkPrefix s 229 data special 26 101 dataRows=true := by decide +kernel
end A359009.FastLower229_26_101
