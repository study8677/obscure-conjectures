import FastTree153
import FastQuadraticChunks
namespace A359009.FastLower153_8_65
open Lean.Grind Std Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)],[(91,0)],[(90,0)],[(89,0)],[(88,0)],[(87,0)],[(86,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 153 data special 8 65 dataRows=true := by decide +kernel
end A359009.FastLower153_8_65
