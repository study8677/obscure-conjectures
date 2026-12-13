import FastTree189
import FastQuadraticChunks
namespace A359009.FastLower189_30_94
open Lean.Grind Std Vertices189 FastTree189
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(126,0)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 189 data special 30 94 dataRows=true := by decide +kernel
end A359009.FastLower189_30_94
