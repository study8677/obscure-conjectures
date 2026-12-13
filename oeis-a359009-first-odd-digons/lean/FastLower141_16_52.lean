import FastTree141
import FastBoolChunks
namespace A359009.FastLower141_16_52
open Lean.Grind Std Vertices141 FastTree141
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(97,0),(105,0),(106,0)],[(98,0),(105,0)],[(100,0),(104,0)],[(100,0),(103,0)],[(101,0),(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)]]
theorem count : dataRows.length=19 := rfl
theorem valid : FastBoolChunks.checkPrefix s 141 data special 16 52 dataRows=true := by decide +kernel
end A359009.FastLower141_16_52
