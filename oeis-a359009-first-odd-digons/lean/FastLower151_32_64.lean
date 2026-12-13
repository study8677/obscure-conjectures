import FastTree151
import FastFactoredChunks
namespace A359009.FastLower151_32_64
open Lean.Grind Std Vertices151 FastTree151
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(103,0),(106,0),(107,0),(108,0),(109,259),(112,260),(117,263),(120,268)],[(104,0),(107,0),(108,0),(109,0),(110,260),(113,261),(118,264),(119,269)],[(105,0),(108,0),(109,0),(110,0),(111,261),(114,262),(118,265)],[(106,0),(109,0),(110,0),(111,0),(113,262),(117,264)],[(108,0),(111,0),(112,0),(114,263),(116,265)],[(109,0),(112,0),(113,0),(114,264),(115,265)],[(110,0),(113,0),(114,0)],[(111,0),(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 151 data special 32 64 dataRows=true := by decide +kernel
end A359009.FastLower151_32_64
