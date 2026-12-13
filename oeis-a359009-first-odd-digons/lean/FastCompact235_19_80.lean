import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_19_80
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(164,0),(175,0)],[(165,0),(174,0)],[(166,0),(173,0)],[(167,0),(172,0)],[(168,0),(171,0)],[(169,0),(170,0)],[(169,0)],[(168,0)],[(167,0)],[(166,0)],[(165,0)],[(164,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 19 80 dataRows=true := by decide +kernel
end A359009.FastCompact235_19_80
