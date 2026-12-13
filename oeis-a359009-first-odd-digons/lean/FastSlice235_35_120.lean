import FastTree235
import FastReducedChunks

namespace A359009.FastSlice235_35_120
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReduced.Rows := [[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
theorem count : dataRows.length=24 := rfl
theorem valid : FastReducedChunks.checkPrefix s 235 data special 35 120 dataRows=true := by decide +kernel
end A359009.FastSlice235_35_120
