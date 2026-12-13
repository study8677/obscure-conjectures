import FastTree189
import FastQuadraticChunks
namespace A359009.FastLower189_29_84
open Lean.Grind Std Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 189 data special 29 84 dataRows=true := by decide +kernel
end A359009.FastLower189_29_84
