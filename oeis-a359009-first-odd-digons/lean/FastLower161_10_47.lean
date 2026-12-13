import FastTree161
import FastQuadraticChunks
namespace A359009.FastLower161_10_47
open Lean.Grind Std Vertices161 FastTree161
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedQuadratic.Rows := [[(108,0),(116,0),(118,0),(120,26361),(124,26360),(125,26366)],[(109,0),(117,0),(119,0),(121,26362),(124,26364)],[(110,0),(118,0),(120,0),(122,26363),(123,26365)],[(111,0),(119,0),(121,0),(122,26364)],[(112,0),(120,0),(121,0)],[(114,0),(120,0)],[(115,0),(119,0)],[(116,0),(118,0)],[(117,0)],[(116,0)],[(115,0)],[(114,0)],[(113,0)],[(112,0)],[(111,0)],[(110,0)],[(109,0)],[(108,0)],[(107,0)],[(106,0)],[(105,0)],[(104,0)],[(103,0)],[(102,0)],[(101,0)],[(100,0)],[(99,0)],[(98,0)],[(97,0)],[(96,0)],[(95,0)],[(94,0)],[(93,0)],[(92,0)]]
theorem count : dataRows.length=34 := rfl
theorem valid : FastQuadraticChunks.checkPrefix s 161 data special 10 47 dataRows=true := by decide +kernel
end A359009.FastLower161_10_47
