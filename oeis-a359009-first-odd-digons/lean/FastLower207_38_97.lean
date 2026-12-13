import FastTree207
import FastQuadraticChunks
namespace A359009.FastLower207_38_97
open Lean.Grind Std Vertices207 FastTree207
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 207 data special 38 97 dataRows=true := by decide +kernel
end A359009.FastLower207_38_97
