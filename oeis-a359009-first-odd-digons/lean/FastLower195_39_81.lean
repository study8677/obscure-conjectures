import FastTree195
import FastBoolChunks
namespace A359009.FastLower195_39_81
open Lean.Grind Std Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(132,0),(137,0),(139,0),(140,0),(142,336),(147,335),(154,334)],[(133,0),(138,0),(140,0),(141,0),(143,337),(148,335),(153,335)],[(134,0),(139,0),(141,0),(142,0),(144,338),(149,336),(152,342)],[(135,0),(140,0),(142,0),(143,0),(145,338),(150,337),(151,344)],[(137,0),(142,0),(143,0),(144,0),(146,339),(150,341)],[(138,0),(143,0),(145,0),(147,340),(149,342)],[(139,0),(144,0),(146,0),(148,341)],[(140,0),(145,0),(147,0)],[(141,0),(146,0)],[(142,0),(145,0)],[(143,0),(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastBoolChunks.checkPrefix s 195 data special 39 81 dataRows=true := by decide +kernel
end A359009.FastLower195_39_81
