import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_26_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 26 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_26_111
