import FastTree175
import FastQuadraticChunks
namespace A359009.FastLower175_20_61
open Lean.Grind Std Vertices175 FastTree175
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(117,0),(126,0),(128,0),(129,0),(131,304),(135,306)],[(118,0),(127,0),(129,0),(130,0),(132,305),(134,31107)],[(119,0),(128,0),(130,0),(131,0),(133,306)],[(120,0),(129,0),(131,0),(132,0)],[(121,0),(130,0),(131,0)],[(122,0),(130,0)],[(123,0),(129,0)],[(124,0),(128,0)],[(125,0),(127,0)],[(126,0)],[(125,0)],[(124,0)],[(123,0)],[(122,0)],[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 175 data special 20 61 dataRows=true := by decide +kernel
end A359009.FastLower175_20_61
