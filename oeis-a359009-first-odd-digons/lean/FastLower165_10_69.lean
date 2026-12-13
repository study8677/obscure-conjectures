import FastTree165
import FastFactoredChunks
namespace A359009.FastLower165_10_69
open Lean.Grind Std Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)]]
theorem count : dataRows.length=14 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 165 data special 10 69 dataRows=true := by decide +kernel
end A359009.FastLower165_10_69
