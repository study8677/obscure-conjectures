import FastTree165
import FastFactoredChunks
namespace A359009.FastLower165_12_54
open Lean.Grind Std Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(115,0),(123,0),(124,0)],[(116,0),(123,0)],[(117,0),(122,0)],[(118,0),(121,0)],[(119,0),(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)]]
theorem count : dataRows.length=29 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 165 data special 12 54 dataRows=true := by decide +kernel
end A359009.FastLower165_12_54
