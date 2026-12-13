import FastTree207
import FastQuadraticChunks
namespace A359009.FastLower207_36_83
open Lean.Grind Std Vertices207 FastTree207
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(139,0),(147,0),(150,0),(151,0),(153,358),(159,357),(161,43421)],[(141,0),(148,0),(151,0),(152,0),(154,359),(159,358),(160,43421)],[(142,0),(149,0),(152,0),(153,0),(155,360),(159,362)],[(143,0),(151,0),(153,0),(154,0),(156,361),(158,43419)],[(144,0),(152,0),(154,0),(155,0),(157,362)],[(145,0),(153,0),(155,0),(156,0)],[(146,0),(154,0),(155,0)],[(147,0),(154,0)],[(148,0),(153,0)],[(150,0),(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)]]
theorem count : dataRows.length=21 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 207 data special 36 83 dataRows=true := by decide +kernel
end A359009.FastLower207_36_83
