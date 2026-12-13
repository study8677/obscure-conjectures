import FastTree229
import FastBoolChunks
namespace A359009.FastLower229_53_106
open Lean.Grind Std Vertices229 FastTree229
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(165,0),(167,0),(168,0),(170,398),(175,396),(177,401)],[(166,0),(168,0),(169,0),(171,399),(176,397)],[(167,0),(169,0),(170,0),(172,399),(175,401)],[(168,0),(170,0),(171,0),(173,400),(174,402)],[(169,0),(171,0),(172,0),(173,401)],[(170,0),(172,0)],[(171,0)],[(170,0)],[(169,0)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastBoolChunks.checkPrefix s 229 data special 53 106 dataRows=true := by decide +kernel
end A359009.FastLower229_53_106
