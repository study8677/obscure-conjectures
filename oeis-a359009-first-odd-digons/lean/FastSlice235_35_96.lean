import FastTree235
import FastReducedChunks

namespace A359009.FastSlice235_35_96
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReduced.Rows := [[(164,0),(175,0)],[(165,0),(174,0)],[(166,0),(173,0)],[(167,0),(172,0)],[(169,0),(171,0)],[(170,0)],[(169,0)],[(168,0)],[(167,0)],[(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[],[]]
theorem count : dataRows.length=24 := rfl
theorem valid : FastReducedChunks.checkPrefix s 235 data special 35 96 dataRows=true := by decide +kernel
end A359009.FastSlice235_35_96
