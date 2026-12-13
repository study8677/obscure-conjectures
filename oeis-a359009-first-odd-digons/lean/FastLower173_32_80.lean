import FastTree173
import FastBoolChunks
namespace A359009.FastLower173_32_80
open Lean.Grind Std Vertices173 FastTree173
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastBoolChunks.checkPrefix s 173 data special 32 80 dataRows=true := by decide +kernel
end A359009.FastLower173_32_80
