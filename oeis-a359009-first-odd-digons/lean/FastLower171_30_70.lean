import FastTree171
import FastBoolChunks
namespace A359009.FastLower171_30_70
open Lean.Grind Std Vertices171 FastTree171
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(117,0),(123,0),(125,0),(126,0),(128,297),(132,299)],[(118,0),(124,0),(126,0),(127,0),(129,298),(131,300)],[(119,0),(125,0),(127,0),(128,0),(130,299)],[(120,0),(126,0),(128,0),(129,0)],[(121,0),(127,0),(128,0)],[(122,0),(127,0)],[(123,0),(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)]]
theorem count : dataRows.length=16 := rfl
theorem valid : FastBoolChunks.checkPrefix s 171 data special 30 70 dataRows=true := by decide +kernel
end A359009.FastLower171_30_70
