import FastTree141
import FastBoolChunks
namespace A359009.FastLower141_1_64
open Lean.Grind Std Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(79,0)],[(78,0)],[(77,0)],[(76,0)],[(75,0)],[(74,0)],[(73,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastBoolChunks.checkPrefix s 141 data special 1 64 dataRows=true := by decide +kernel
end A359009.FastLower141_1_64
