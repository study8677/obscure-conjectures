import FastTree203
import FastQuadraticChunks
namespace A359009.FastLower203_34_79
open Lean.Grind Std Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(135,0),(143,0),(146,0),(147,0),(149,350),(155,350),(159,41769)],[(136,0),(144,0),(147,0),(148,0),(150,351),(156,350),(158,41770)],[(137,0),(145,0),(148,0),(149,0),(151,352),(156,351),(157,41770)],[(138,0),(146,0),(149,0),(150,0),(152,353),(156,355)],[(139,0),(147,0),(150,0),(151,0),(153,354),(155,41768)],[(141,0),(149,0),(151,0),(152,0),(154,355)],[(142,0),(150,0),(152,0),(153,0)],[(143,0),(151,0),(152,0)],[(144,0),(151,0)],[(145,0),(150,0)],[(146,0),(149,0)],[(147,0),(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 203 data special 34 79 dataRows=true := by decide +kernel
end A359009.FastLower203_34_79
