import FastTree151
import FastFactoredChunks
namespace A359009.FastLower151_33_71
open Lean.Grind Std Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(111,0),(113,0),(114,0)],[(112,0),(113,0)],[(112,0)],[(111,0)],[(110,0)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 151 data special 33 71 dataRows=true := by decide +kernel
end A359009.FastLower151_33_71
