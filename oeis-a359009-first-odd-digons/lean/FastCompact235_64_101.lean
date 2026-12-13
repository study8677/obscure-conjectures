import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_64_101
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(177,400),(186,412),(192,421),(196,427),(199,431)],[(177,401),(186,412),(192,421),(197,427),(198,432)],[(178,402),(187,413),(193,422),(197,428)],[(179,403),(187,414),(193,422),(196,428)],[(180,404),(188,415),(194,423),(195,429)],[(181,405),(189,416),(194,424)],[(181,406),(189,416),(193,424)],[(182,407),(189,417),(192,424)],[(183,408),(190,418),(191,425)],[(183,409),(190,418)],[(184,410),(189,419)],[(184,411),(188,419)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 64 101 dataRows=true := by decide +kernel
end A359009.FastCompact235_64_101
