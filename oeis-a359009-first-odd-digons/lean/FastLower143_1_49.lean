import FastTree143
import FastBoolChunks
namespace A359009.FastLower143_1_49
open Lean.Grind Std Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)],[(85,0)],[(84,0)],[(83,0)],[(82,0)],[(81,0)],[(80,0)],[(79,0)],[(78,0)],[(77,0)],[(76,0)],[(75,0)],[(74,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastBoolChunks.checkPrefix s 143 data special 1 49 dataRows=true := by decide +kernel
end A359009.FastLower143_1_49
