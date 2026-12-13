import FastTree169
import FastBoolChunks
namespace A359009.FastLower169_30_72
open Lean.Grind Std Vertices169 FastTree169
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(118,0),(124,0),(126,0),(127,0),(128,296)],[(119,0),(125,0),(127,0)],[(121,0),(126,0)],[(122,0),(125,0)],[(123,0),(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)]]
theorem count : dataRows.length=13 := rfl
theorem valid : FastBoolChunks.checkPrefix s 169 data special 30 72 dataRows=true := by decide +kernel
end A359009.FastLower169_30_72
