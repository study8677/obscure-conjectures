import FastTree235
import FastSignedChunks
namespace A359009.FastCompact235_2_75
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedSigned.Rows := [[(163,0)],[(162,0)],[(161,0)],[(160,0)],[(159,0)],[(158,0)],[(157,0)],[(156,0)],[(155,0)],[(154,0)],[(153,0)],[(152,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastSignedChunks.checkPrefix s 235 data special 2 75 dataRows=true := by decide +kernel
end A359009.FastCompact235_2_75
