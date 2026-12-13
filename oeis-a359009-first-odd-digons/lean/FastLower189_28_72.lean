import FastTree189
import FastQuadraticChunks
namespace A359009.FastLower189_28_72
open Lean.Grind Std Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(127,0),(135,0),(138,0),(139,0),(141,328),(146,327)],[(128,0),(136,0),(139,0),(140,0),(142,329),(145,36241)],[(129,0),(138,0),(140,0),(141,0),(143,330),(144,36242)],[(130,0),(139,0),(141,0),(142,0),(143,36241)],[(131,0),(140,0),(142,0)],[(132,0),(141,0)],[(133,0),(140,0)],[(134,0),(139,0)],[(135,0),(138,0)],[(136,0),(137,0)],[(136,0)],[(135,0)],[(134,0)],[(133,0)],[(132,0)],[(131,0)],[(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)]]
theorem count : dataRows.length=23 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 189 data special 28 72 dataRows=true := by decide +kernel
end A359009.FastLower189_28_72
