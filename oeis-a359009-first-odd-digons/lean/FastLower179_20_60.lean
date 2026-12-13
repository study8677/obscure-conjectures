import FastTree179
import FastQuadraticChunks
namespace A359009.FastLower179_20_60
open Lean.Grind Std Vertices179 FastTree179
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(118,0),(127,0),(129,0),(130,0),(132,309),(137,308),(140,32535)],[(119,0),(128,0),(130,0),(131,0),(133,310),(138,309),(139,32536)],[(120,0),(129,0),(131,0),(132,0),(134,311),(138,32533)],[(121,0),(130,0),(132,0),(133,0),(135,312),(137,32534)],[(122,0),(131,0),(133,0),(134,0),(136,313)],[(123,0),(132,0),(134,0),(135,0)],[(124,0),(133,0),(134,0)],[(125,0),(133,0)],[(126,0),(132,0)],[(127,0),(131,0)],[(128,0),(130,0)],[(129,0)],[(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)]]
theorem count : dataRows.length=30 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 179 data special 20 60 dataRows=true := by decide +kernel
end A359009.FastLower179_20_60
