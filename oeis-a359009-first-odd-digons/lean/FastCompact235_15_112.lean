import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_15_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)],[(134,0)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 15 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_15_112
