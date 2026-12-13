import FastTree173
import FastBoolChunks
namespace A359009.FastLower173_31_72
open Lean.Grind Std Vertices173 FastTree173
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(119,0),(125,0),(127,0),(128,0),(130,301),(133,303)],[(120,0),(126,0),(128,0),(129,0),(131,302),(132,304)],[(121,0),(127,0),(129,0),(130,0),(131,303)],[(122,0),(128,0),(130,0)],[(124,0),(129,0)],[(125,0),(128,0)],[(126,0),(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)]]
theorem count : dataRows.length=15 := rfl
theorem valid : FastBoolChunks.checkPrefix s 173 data special 31 72 dataRows=true := by decide +kernel
end A359009.FastLower173_31_72
