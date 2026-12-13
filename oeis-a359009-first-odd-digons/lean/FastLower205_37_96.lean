import FastTree205
import FastQuadraticChunks
namespace A359009.FastLower205_37_96
open Lean.Grind Std Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 205 data special 37 96 dataRows=true := by decide +kernel
end A359009.FastLower205_37_96
