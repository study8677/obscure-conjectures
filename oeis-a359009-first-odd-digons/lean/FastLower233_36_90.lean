import FastTree233
import FastFactoredChunks
namespace A359009.FastLower233_36_90
open Lean.Grind Std Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(156,0),(166,0),(170,0),(171,0),(173,404),(178,406),(180,411)],[(157,0),(167,0),(171,0),(172,0),(174,405),(178,407),(179,411)],[(158,0),(169,0),(172,0),(173,0),(175,406),(178,408)],[(160,0),(170,0),(173,0),(174,0),(176,407),(177,409)],[(161,0),(171,0),(174,0),(175,0),(176,408)],[(162,0),(172,0),(175,0)],[(163,0),(173,0),(174,0)],[(164,0),(173,0)],[(165,0),(172,0)],[(166,0),(171,0)],[(167,0),(170,0)],[(168,0),(169,0)],[(168,0)],[(167,0)],[(166,0)],[(165,0)],[(164,0)],[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 233 data special 36 90 dataRows=true := by decide +kernel
end A359009.FastLower233_36_90
