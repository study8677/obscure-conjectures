import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_57_106
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(165,0),(166,0),(167,404),(168,402),(171,403),(178,406),(186,413),(187,421)],[(166,0),(167,0),(168,406),(169,403),(172,404),(179,407),(186,414)],[(167,0),(168,0),(169,0),(170,404),(173,405),(180,408),(185,415)],[(168,0),(169,0),(170,0),(171,405),(174,406),(180,409),(184,415)],[(169,0),(170,0),(171,0),(172,406),(175,407),(181,410),(183,416)],[(171,0),(172,0),(173,407),(176,408),(182,411)],[(172,0),(173,0),(174,408),(177,409),(181,412)],[(173,0),(174,0),(175,409),(178,410),(180,413)],[(174,0),(175,0),(176,410),(179,411)],[(175,0),(176,0),(177,411),(178,412)],[(176,0),(177,0)],[(176,0)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 57 106 dataRows=true := by decide +kernel
end A359009.FastCompact235_57_106
