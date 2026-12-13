import FastTree169
import FastBoolChunks
namespace A359009.FastLower169_29_67
open Lean.Grind Std Vertices169 FastTree169
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(113,0),(120,0),(122,0),(123,0),(125,292),(130,291),(132,298)],[(114,0),(121,0),(123,0),(124,0),(126,293),(131,292)],[(116,0),(122,0),(124,0),(125,0),(127,294),(130,296)],[(117,0),(123,0),(125,0),(126,0),(128,295),(129,297)],[(118,0),(124,0),(126,0),(127,0),(128,296)],[(119,0),(125,0),(127,0)],[(120,0),(126,0)],[(121,0),(125,0)],[(122,0),(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastBoolChunks.checkPrefix s 169 data special 29 67 dataRows=true := by decide +kernel
end A359009.FastLower169_29_67
