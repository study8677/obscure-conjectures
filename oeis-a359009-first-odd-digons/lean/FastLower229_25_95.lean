import FastTree229
import FastBoolChunks
namespace A359009.FastLower229_25_95
open Lean.Grind Std Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)]]
theorem count : dataRows.length=20 := rfl
theorem valid : FastBoolChunks.checkPrefix s 229 data special 25 95 dataRows=true := by decide +kernel
end A359009.FastLower229_25_95
