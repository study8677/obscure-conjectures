import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_46_107
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(170,0),(175,0)],[(171,0),(174,0)],[(172,0),(173,0)],[(172,0)],[(171,0)],[(170,0)],[(169,0)],[(168,0)],[(167,0)],[(166,0)],[(165,0)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 46 107 dataRows=true := by decide +kernel
end A359009.FastCompact235_46_107
