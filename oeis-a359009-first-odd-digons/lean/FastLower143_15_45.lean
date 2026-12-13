import FastTree143
import FastBoolChunks
namespace A359009.FastLower143_15_45
open Lean.Grind Std Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(92,0),(99,0),(101,0),(102,0),(104,245),(109,244),(113,244),(114,255)],[(93,0),(100,0),(102,0),(103,0),(105,246),(110,245),(113,245)],[(94,0),(101,0),(103,0),(104,0),(106,247),(110,249),(112,253)],[(95,0),(103,0),(105,0),(107,248),(111,247)],[(96,0),(104,0),(106,0),(108,249),(110,251)],[(97,0),(105,0),(107,0),(109,250)],[(98,0),(106,0),(108,0)],[(99,0),(107,0)],[(100,0),(106,0)],[(101,0),(105,0)],[(102,0),(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastBoolChunks.checkPrefix s 143 data special 15 45 dataRows=true := by decide +kernel
end A359009.FastLower143_15_45
