import FastTree143
import FastBoolChunks
namespace A359009.FastLower143_18_61
open Lean.Grind Std Vertices143 FastTree143
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastBoolChunks.checkPrefix s 143 data special 18 61 dataRows=true := by decide +kernel
end A359009.FastLower143_18_61
