import FastTree231
import FastFactoredChunks
namespace A359009.FastLower231_35_91
open Lean.Grind Std Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(157,0),(168,0),(171,0),(172,0),(174,403),(176,405)],[(158,0),(169,0),(172,0),(173,0),(175,404)],[(160,0),(170,0),(173,0),(174,0)],[(161,0),(171,0),(173,0)],[(162,0),(172,0)],[(163,0),(171,0)],[(164,0),(170,0)],[(165,0),(169,0)],[(166,0),(168,0)],[(167,0)],[(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)]]
theorem count : dataRows.length=25 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 231 data special 35 91 dataRows=true := by decide +kernel
end A359009.FastLower231_35_91
