import FastTree227
import FastBoolChunks
namespace A359009.FastLower227_52_103
open Lean.Grind Std Vertices227 FastTree227
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedBool.Rows := [[(161,0),(164,0),(165,0),(167,393),(172,392),(177,391)],[(162,0),(165,0),(166,0),(168,394),(173,392),(176,397)],[(163,0),(166,0),(167,0),(169,395),(174,393),(175,398)],[(164,0),(167,0),(168,0),(170,396),(174,394)],[(165,0),(168,0),(169,0),(171,396),(173,398)],[(167,0),(169,0),(170,0),(171,397),(172,398)],[(168,0),(170,0),(171,0)],[(169,0),(170,0)],[(169,0)],[(168,0)],[(167,0)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastBoolChunks.checkPrefix s 227 data special 52 103 dataRows=true := by decide +kernel
end A359009.FastLower227_52_103
