import FastTree165
import FastFactoredChunks
namespace A359009.FastLower165_37_70
open Lean.Grind Std Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(112,0),(114,0),(115,0),(116,283),(117,281),(120,282),(126,285),(131,291),(133,296)],[(113,0),(115,0),(116,0),(117,285),(118,282),(121,283),(127,286),(132,292)],[(114,0),(116,0),(117,0),(118,0),(119,283),(122,284),(128,287),(131,293)],[(115,0),(117,0),(118,0),(119,0),(120,284),(123,285),(128,288),(130,293)],[(116,0),(119,0),(120,0),(121,285),(124,286),(129,289)],[(118,0),(120,0),(121,0),(122,286),(125,287),(128,290)],[(119,0),(121,0),(122,0),(124,287),(127,289)],[(120,0),(122,0),(123,0),(125,288),(126,290)],[(121,0),(123,0),(124,0),(125,289)],[(122,0),(124,0)],[(123,0)],[(122,0)],[(121,0)]]
theorem count : dataRows.length=13 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 165 data special 37 70 dataRows=true := by decide +kernel
end A359009.FastLower165_37_70
