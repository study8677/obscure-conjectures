import FastTree171
import FastBoolChunks
namespace A359009.FastLower171_31_84
open Lean.Grind Std Vertices171 FastTree171
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(119,0)],[(118,0)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastBoolChunks.checkPrefix s 171 data special 31 84 dataRows=true := by decide +kernel
end A359009.FastLower171_31_84
