import FastTree165
import FastFactoredChunks
namespace A359009.FastLower165_38_80
open Lean.Grind Std Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(123,0),(124,0)],[(123,0)],[(122,0)]]
theorem count : dataRows.length=3 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 165 data special 38 80 dataRows=true := by decide +kernel
end A359009.FastLower165_38_80
