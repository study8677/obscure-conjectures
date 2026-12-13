import FastTree235
import FastReducedChunks

namespace A359009.FastSlice235_33_216
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReduced.Rows := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem count : dataRows.length=19 := rfl
theorem valid : FastReducedChunks.checkPrefix s 235 data special 33 216 dataRows=true := by decide +kernel
end A359009.FastSlice235_33_216
