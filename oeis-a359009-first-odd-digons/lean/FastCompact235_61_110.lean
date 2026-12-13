import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_61_110
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(178,406),(186,413),(187,421)],[(179,407),(186,414)],[(180,408),(185,415)],[(180,409),(184,415)],[(181,410),(183,416)],[(182,411)],[(181,412)],[(180,413)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 61 110 dataRows=true := by decide +kernel
end A359009.FastCompact235_61_110
