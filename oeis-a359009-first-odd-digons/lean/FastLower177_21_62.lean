import FastTree177
import FastQuadraticChunks
namespace A359009.FastLower177_21_62
open Lean.Grind Std Vertices177 FastTree177
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(118,0),(127,0),(129,0),(130,0),(132,307),(137,306)],[(119,0),(128,0),(130,0),(131,0),(133,308),(136,31816)],[(120,0),(129,0),(131,0),(132,0),(134,309),(135,31817)],[(121,0),(130,0),(132,0),(133,0),(134,31816)],[(122,0),(131,0),(133,0)],[(123,0),(132,0)],[(124,0),(131,0)],[(125,0),(130,0)],[(126,0),(129,0)],[(127,0),(128,0)],[(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 177 data special 21 62 dataRows=true := by decide +kernel
end A359009.FastLower177_21_62
