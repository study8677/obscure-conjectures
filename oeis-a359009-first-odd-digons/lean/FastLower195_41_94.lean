import FastTree195
import FastBoolChunks
namespace A359009.FastLower195_41_94
open Lean.Grind Std Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(143,0)],[(142,0)],[(141,0)],[(140,0)]]
theorem count : dataRows.length=4 := rfl
theorem valid : FastBoolChunks.checkPrefix s 195 data special 41 94 dataRows=true := by decide +kernel
end A359009.FastLower195_41_94
