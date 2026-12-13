import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_13_110
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 13 110 dataRows=true := by decide +kernel
end A359009.FastCompact235_13_110
