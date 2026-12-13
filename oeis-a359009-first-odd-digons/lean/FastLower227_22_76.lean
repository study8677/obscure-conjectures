import FastTree227
import FastBoolChunks
namespace A359009.FastLower227_22_76
open Lean.Grind Std Vertices227 FastTree227
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(153,0),(165,0),(167,0),(168,0),(170,395),(174,397)],[(154,0),(166,0),(168,0),(169,0),(171,396),(173,398)],[(155,0),(167,0),(169,0),(170,0),(172,397)],[(156,0),(168,0),(171,0)],[(157,0),(169,0),(170,0)],[(158,0),(169,0)],[(159,0),(168,0)],[(160,0),(167,0)],[(161,0),(166,0)],[(162,0),(165,0)],[(163,0),(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)],[(151,0)],[(150,0)],[(149,0)],[(148,0)],[(147,0)],[(146,0)],[(145,0)],[(144,0)],[(143,0)],[(142,0)],[(141,0)],[(140,0)],[(139,0)],[(138,0)],[(137,0)]]
theorem count : dataRows.length=38 := rfl
theorem valid : FastBoolChunks.checkPrefix s 227 data special 22 76 dataRows=true := by decide +kernel
end A359009.FastLower227_22_76
