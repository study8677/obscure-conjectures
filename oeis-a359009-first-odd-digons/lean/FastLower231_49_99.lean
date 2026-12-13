import FastTree231
import FastFactoredChunks
namespace A359009.FastLower231_49_99
open Lean.Grind Std Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(159,0),(163,0),(165,0),(166,0),(167,397),(170,398),(177,401),(182,408)],[(160,0),(164,0),(166,0),(167,0),(168,398),(171,399),(177,402),(181,408)],[(161,0),(165,0),(167,0),(168,0),(169,399),(172,400),(178,403),(180,409)],[(162,0),(167,0),(168,0),(169,0),(170,400),(174,401),(179,405)],[(163,0),(168,0),(169,0),(170,0),(172,401),(176,403),(178,407)],[(164,0),(169,0),(170,0),(171,0),(173,402),(177,404)],[(165,0),(170,0),(171,0),(172,0),(174,403),(176,405)],[(167,0),(171,0),(173,0),(175,404)],[(168,0),(172,0),(174,0)],[(169,0),(173,0)],[(170,0),(172,0)],[(171,0)],[(170,0)],[(169,0)],[(168,0)],[(167,0)],[(166,0)]]
theorem count : dataRows.length=17 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 231 data special 49 99 dataRows=true := by decide +kernel
end A359009.FastLower231_49_99
