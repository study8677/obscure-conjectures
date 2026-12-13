import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_63_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(183,410),(187,418)],[(184,411),(186,419)],[(184,412),(185,419)],[(184,413)],[(183,414)],[(182,415)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 63 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_63_112
