import FastTree235
import FastSignedChunks

namespace A359009.FastSignedSlice235_30_84
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(156,0),(167,0),(171,0),(172,0),(174,407),(179,409),(182,414)],[(157,0),(169,0),(172,0),(173,0),(175,408),(180,410),(181,415)],[(158,0),(170,0),(173,0),(174,0),(176,409),(180,411)],[(159,0),(171,0),(174,0),(175,0),(177,410),(179,412)],[(160,0),(172,0),(175,0),(176,0),(178,411)],[(161,0),(173,0),(176,0),(177,0)],[(162,0),(174,0),(176,0)],[(163,0),(175,0)],[(164,0),(174,0)],[(165,0),(173,0)],[(166,0),(172,0)],[(167,0),(171,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 30 84 dataRows=true := by decide +kernel
end A359009.FastSignedSlice235_30_84
