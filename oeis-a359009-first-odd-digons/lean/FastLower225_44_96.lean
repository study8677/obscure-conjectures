import FastTree225
import FastQuadraticChunks
namespace A359009.FastLower225_44_96
open Lean.Grind Std Vertices225 FastTree225
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(156,0),(162,0),(164,0),(165,0),(167,390),(172,392),(174,51247)],[(157,0),(163,0),(165,0),(166,0),(168,391),(173,390)],[(158,0),(164,0),(166,0),(167,0),(169,392),(172,51244)],[(159,0),(165,0),(167,0),(168,0),(170,393),(171,51245)],[(160,0),(166,0),(168,0),(169,0),(170,51244)],[(161,0),(167,0),(169,0)],[(162,0),(168,0)],[(163,0),(167,0)],[(165,0),(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 225 data special 44 96 dataRows=true := by decide +kernel
end A359009.FastLower225_44_96
