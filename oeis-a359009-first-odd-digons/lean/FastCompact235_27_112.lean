import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_27_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 27 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_27_112
