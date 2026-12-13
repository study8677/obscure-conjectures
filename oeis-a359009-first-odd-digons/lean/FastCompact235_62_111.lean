import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_62_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(181,408),(187,416)],[(182,409),(186,417)],[(182,410),(185,417)],[(183,411),(184,418)],[(183,412)],[(182,413)],[(181,414)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 62 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_62_111
