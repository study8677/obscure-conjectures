import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_64_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(185,412),(187,420)],[(186,413)],[(185,414)],[(184,415)],[(183,416)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 64 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_64_113
