import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_4_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedSigned.Rows := [[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 4 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_4_113
