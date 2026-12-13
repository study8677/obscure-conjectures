import FastTree233
import FastBoolChunks
namespace A359009.FastLower233_54_105
open Lean.Grind Std Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(164,0),(166,0),(167,0),(168,0),(170,402),(175,402),(183,400)],[(165,0),(167,0),(168,0),(169,0),(171,403),(176,402),(182,401)],[(167,0),(169,0),(170,0),(172,404),(177,403),(181,402)],[(168,0),(170,0),(171,0),(173,405),(178,403),(180,408)],[(169,0),(171,0),(172,0),(174,406),(179,404)],[(170,0),(172,0),(173,0),(175,406),(178,408)],[(171,0),(173,0),(174,0),(176,407),(177,409)],[(172,0),(174,0),(175,0),(176,408)],[(173,0),(175,0)],[(174,0)],[(173,0)],[(172,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastBoolChunks.checkPrefix s 233 data special 54 105 dataRows=true := by decide +kernel
end A359009.FastLower233_54_105
