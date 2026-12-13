import FastTree235
import FastSignedChunks

namespace A359009.FastSignedSlice235_30_180
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedSigned.Rows := [[],[],[],[],[],[],[],[],[],[],[],[]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 30 180 dataRows=true := by decide +kernel
end A359009.FastSignedSlice235_30_180
