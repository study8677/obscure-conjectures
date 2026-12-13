import FastTree141
import FastBoolChunks
namespace A359009.FastLower141_14_44
open Lean.Grind Std Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(91,0),(98,0),(100,0),(101,0),(103,242),(108,241),(111,241),(112,251)],[(92,0),(99,0),(101,0),(102,0),(104,243),(108,245),(111,249)],[(93,0),(101,0),(103,0),(105,244),(109,243),(110,249)],[(94,0),(102,0),(104,0),(106,245),(109,247)],[(96,0),(103,0),(105,0),(107,246),(108,248)],[(97,0),(104,0),(106,0),(107,247)],[(98,0),(105,0),(106,0)],[(99,0),(105,0)],[(100,0),(104,0)],[(101,0),(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastBoolChunks.checkPrefix s 141 data special 14 44 dataRows=true := by decide +kernel
end A359009.FastLower141_14_44
