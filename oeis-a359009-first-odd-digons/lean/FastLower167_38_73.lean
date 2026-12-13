import FastTree167
import FastFactoredChunks
namespace A359009.FastLower167_38_73
open Lean.Grind Std Vertices167 FastTree167
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(116,0),(118,0),(119,0),(120,286),(123,287),(129,290),(133,296)],[(117,0),(119,0),(120,0),(121,287),(124,288),(129,291),(132,296)],[(118,0),(120,0),(121,0),(122,288),(125,289),(130,292),(131,297)],[(119,0),(121,0),(122,0),(123,289),(126,290),(130,293)],[(120,0),(122,0),(123,0),(124,290),(127,291),(129,294)],[(121,0),(123,0),(124,0),(126,291),(128,293)],[(122,0),(124,0),(125,0),(126,292),(127,293)],[(123,0),(125,0),(126,0)],[(124,0),(125,0)],[(124,0)],[(123,0)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 167 data special 38 73 dataRows=true := by decide +kernel
end A359009.FastLower167_38_73
