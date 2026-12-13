import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_8_105
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedSigned.Rows := [[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 8 105 dataRows=true := by decide +kernel
end A359009.FastCompact235_8_105
