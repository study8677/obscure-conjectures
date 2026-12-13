import FastTree193
import FastBoolChunks
namespace A359009.FastLower193_39_85
open Lean.Grind Std Vertices193 FastTree193
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(136,0),(141,0),(142,0),(143,0),(145,336),(148,338)],[(137,0),(142,0),(144,0),(146,337),(147,339)],[(138,0),(143,0),(145,0),(146,338)],[(139,0),(144,0),(145,0)],[(140,0),(144,0)],[(142,0),(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastBoolChunks.checkPrefix s 193 data special 39 85 dataRows=true := by decide +kernel
end A359009.FastLower193_39_85
