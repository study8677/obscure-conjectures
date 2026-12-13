import FastTree219
import FastQuadraticChunks
namespace A359009.FastLower219_41_91
open Lean.Grind Std Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(149,0),(156,0),(159,0),(160,0),(162,379),(167,381),(170,48566)],[(151,0),(158,0),(160,0),(161,0),(163,380),(168,382),(169,48567)],[(152,0),(159,0),(161,0),(162,0),(164,381),(168,383)],[(153,0),(160,0),(162,0),(163,0),(165,382),(167,48564)],[(154,0),(161,0),(163,0),(164,0),(166,383)],[(155,0),(162,0),(164,0),(165,0)],[(156,0),(163,0),(164,0)],[(157,0),(163,0)],[(159,0),(162,0)],[(160,0),(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)]]
theorem count : dataRows.length=19 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 219 data special 41 91 dataRows=true := by decide +kernel
end A359009.FastLower219_41_91
