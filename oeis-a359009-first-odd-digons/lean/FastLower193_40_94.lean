import FastTree193
import FastBoolChunks
namespace A359009.FastLower193_40_94
open Lean.Grind Std Vertices193 FastTree193
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(140,0)],[(139,0)],[(138,0)]]
theorem count : dataRows.length=3 := rfl
theorem valid : FastBoolChunks.checkPrefix s 193 data special 40 94 dataRows=true := by decide +kernel
end A359009.FastLower193_40_94
