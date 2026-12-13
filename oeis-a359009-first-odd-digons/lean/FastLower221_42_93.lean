import FastTree221
import FastQuadraticChunks
namespace A359009.FastLower221_42_93
open Lean.Grind Std Vertices221 FastTree221
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(152,0),(159,0),(161,0),(162,0),(164,383),(169,385),(171,49452)],[(153,0),(160,0),(162,0),(163,0),(165,384),(170,383)],[(154,0),(161,0),(163,0),(164,0),(166,385),(169,49449)],[(155,0),(162,0),(164,0),(165,0),(167,386),(168,49450)],[(156,0),(163,0),(165,0),(166,0),(167,49449)],[(158,0),(164,0),(166,0)],[(159,0),(165,0)],[(160,0),(164,0)],[(161,0),(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)]]
theorem count : dataRows.length=18 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 221 data special 42 93 dataRows=true := by decide +kernel
end A359009.FastLower221_42_93
