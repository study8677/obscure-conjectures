import FastTree167
import FastFactoredChunks
namespace A359009.FastLower167_10_57
open Lean.Grind Std Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)]]
theorem count : dataRows.length=27 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 167 data special 10 57 dataRows=true := by decide +kernel
end A359009.FastLower167_10_57
