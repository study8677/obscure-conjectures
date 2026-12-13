import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_59_108
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(168,402),(171,403),(178,406),(186,413),(187,421)],[(169,403),(172,404),(179,407),(186,414)],[(170,404),(173,405),(180,408),(185,415)],[(171,405),(174,406),(180,409),(184,415)],[(172,406),(175,407),(181,410),(183,416)],[(173,407),(176,408),(182,411)],[(174,408),(177,409),(181,412)],[(175,409),(178,410),(180,413)],[(176,410),(179,411)],[(177,411),(178,412)]]
theorem count : dataRows.length=10 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 59 108 dataRows=true := by decide +kernel
end A359009.FastCompact235_59_108
