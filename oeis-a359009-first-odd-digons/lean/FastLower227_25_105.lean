import FastTree227
import FastBoolChunks
namespace A359009.FastLower227_25_105
open Lean.Grind Std Vertices227 FastTree227
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastBoolChunks.checkPrefix s 227 data special 25 105 dataRows=true := by decide +kernel
end A359009.FastLower227_25_105
