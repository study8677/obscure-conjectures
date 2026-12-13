import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_8_117
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedSigned.Rows := [[(127,0)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 8 117 dataRows=true := by decide +kernel
end A359009.FastCompact235_8_117
