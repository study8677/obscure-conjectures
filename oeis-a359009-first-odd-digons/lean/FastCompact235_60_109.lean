import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_60_109
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(173,404),(181,408),(187,416)],[(175,405),(183,410),(186,418)],[(176,406),(183,411),(185,418)],[(177,407),(184,412)],[(178,408),(183,413)],[(179,409),(182,414)],[(179,410),(181,414)],[(180,411)],[(179,412)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 60 109 dataRows=true := by decide +kernel
end A359009.FastCompact235_60_109
