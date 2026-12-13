import FastTree235
import FastSignedChunks

namespace A359009.FastSignedSlice235_30_108
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[],[]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 30 108 dataRows=true := by decide +kernel
end A359009.FastSignedSlice235_30_108
