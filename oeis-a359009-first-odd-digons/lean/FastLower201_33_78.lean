import FastTree201
import FastQuadraticChunks
namespace A359009.FastLower201_33_78
open Lean.Grind Std Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(134,0),(142,0),(145,0),(146,0),(148,347),(154,346),(157,40956)],[(135,0),(143,0),(146,0),(147,0),(149,348),(154,350),(156,40957)],[(136,0),(144,0),(147,0),(148,0),(150,349),(155,348)],[(137,0),(145,0),(148,0),(149,0),(151,350),(154,40954)],[(138,0),(146,0),(149,0),(150,0),(152,351),(153,40955)],[(139,0),(147,0),(150,0),(151,0),(152,40954)],[(140,0),(149,0),(151,0)],[(142,0),(150,0)],[(143,0),(149,0)],[(144,0),(148,0)],[(145,0),(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)],[(136,0)],[(135,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 201 data special 33 78 dataRows=true := by decide +kernel
end A359009.FastLower201_33_78
