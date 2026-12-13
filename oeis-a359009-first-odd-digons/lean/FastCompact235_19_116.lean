import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_19_116
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[(139,0)],[(138,0)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 19 116 dataRows=true := by decide +kernel
end A359009.FastCompact235_19_116
