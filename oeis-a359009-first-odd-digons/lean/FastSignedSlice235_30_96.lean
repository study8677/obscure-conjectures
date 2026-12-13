import FastTree235
import FastSignedChunks

namespace A359009.FastSignedSlice235_30_96
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(168,0),(170,0)],[(169,0)],[(168,0)],[(167,0)],[(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 30 96 dataRows=true := by decide +kernel
end A359009.FastSignedSlice235_30_96
