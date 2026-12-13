import FastTree203
import FastQuadraticChunks
namespace A359009.FastLower203_36_88
open Lean.Grind Std Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(144,0),(151,0),(152,0)],[(145,0),(151,0)],[(146,0),(150,0)],[(147,0),(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 203 data special 36 88 dataRows=true := by decide +kernel
end A359009.FastLower203_36_88
