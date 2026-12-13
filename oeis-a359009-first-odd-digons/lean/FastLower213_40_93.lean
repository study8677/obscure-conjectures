import FastTree213
import FastQuadraticChunks
namespace A359009.FastLower213_40_93
open Lean.Grind Std Vertices213 FastTree213
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(150,0),(157,0),(159,0),(160,0),(161,45955)],[(152,0),(158,0),(160,0)],[(153,0),(159,0)],[(154,0),(158,0)],[(155,0),(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 213 data special 40 93 dataRows=true := by decide +kernel
end A359009.FastLower213_40_93
