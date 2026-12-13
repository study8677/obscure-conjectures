import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_62_99
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(170,396),(182,405),(189,417),(194,424),(198,429),(199,433)],[(171,397),(183,406),(190,418),(195,425),(198,430)],[(172,398),(183,407),(190,418),(195,425),(197,430)],[(173,399),(184,408),(191,419),(196,426)],[(174,400),(184,409),(191,419),(195,426)],[(175,401),(185,410),(191,420),(194,426)],[(176,402),(185,411),(191,420),(193,426)],[(177,403),(186,412),(192,421)],[(178,404),(186,413),(191,421)],[(179,405),(187,414),(190,422)],[(180,406),(188,415),(189,423)],[(180,407),(188,415)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 62 99 dataRows=true := by decide +kernel
end A359009.FastCompact235_62_99
