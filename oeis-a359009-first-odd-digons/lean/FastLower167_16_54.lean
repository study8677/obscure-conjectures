import FastTree167
import FastFactoredChunks
namespace A359009.FastLower167_16_54
open Lean.Grind Std Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(110,0),(119,0),(121,0),(122,0),(124,289),(128,291),(130,295)],[(112,0),(120,0),(122,0),(123,0),(125,290),(129,292)],[(113,0),(122,0),(124,0),(126,291),(128,293)],[(114,0),(123,0),(125,0),(127,292)],[(115,0),(124,0),(126,0)],[(116,0),(125,0)],[(117,0),(124,0)],[(118,0),(123,0)],[(119,0),(122,0)],[(120,0),(121,0)],[(120,0)],[(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)]]
theorem count : dataRows.length=30 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 167 data special 16 54 dataRows=true := by decide +kernel
end A359009.FastLower167_16_54
