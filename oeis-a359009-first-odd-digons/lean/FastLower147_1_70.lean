import FastTree147
import FastQuadraticChunks
namespace A359009.FastLower147_1_70
open Lean.Grind Std Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(79,0)],[(78,0)],[(77,0)],[(76,0)]]
theorem count : dataRows.length=4 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 147 data special 1 70 dataRows=true := by decide +kernel
end A359009.FastLower147_1_70
