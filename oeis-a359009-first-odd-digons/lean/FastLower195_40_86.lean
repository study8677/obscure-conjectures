import FastTree195
import FastBoolChunks
namespace A359009.FastLower195_40_86
open Lean.Grind Std Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(137,0),(142,0),(143,0),(144,0),(146,339),(150,341)],[(138,0),(143,0),(144,0),(145,0),(147,340),(149,342)],[(139,0),(144,0),(146,0),(148,341)],[(141,0),(145,0),(147,0)],[(142,0),(146,0)],[(143,0),(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastBoolChunks.checkPrefix s 195 data special 40 86 dataRows=true := by decide +kernel
end A359009.FastLower195_40_86
