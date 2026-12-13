import FastTree203
import FastQuadraticChunks
namespace A359009.FastLower203_35_84
open Lean.Grind Std Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(140,0),(148,0),(150,0),(151,0),(153,354),(155,41768)],[(141,0),(149,0),(151,0),(152,0),(154,355)],[(142,0),(150,0),(152,0),(153,0)],[(143,0),(151,0),(152,0)],[(144,0),(151,0)],[(145,0),(150,0)],[(147,0),(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 203 data special 35 84 dataRows=true := by decide +kernel
end A359009.FastLower203_35_84
