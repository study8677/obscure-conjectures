import FastTree163
import FastQuadraticChunks
namespace A359009.FastLower163_10_46
open Lean.Grind Std Vertices163 FastTree163
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(108,0),(116,0),(118,0),(121,281),(125,27012),(127,27012),(128,27022)],[(109,0),(117,0),(119,0),(122,281),(126,27012),(127,27019)],[(110,0),(118,0),(120,0),(123,281),(126,27013)],[(111,0),(119,0),(121,0),(123,27016),(125,27018)],[(112,0),(120,0),(122,0),(124,27017)],[(113,0),(121,0),(123,0)],[(114,0),(122,0)],[(115,0),(121,0)],[(117,0),(120,0)],[(118,0),(119,0)],[(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)]]
theorem count : dataRows.length=36 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 163 data special 10 46 dataRows=true := by decide +kernel
end A359009.FastLower163_10_46
