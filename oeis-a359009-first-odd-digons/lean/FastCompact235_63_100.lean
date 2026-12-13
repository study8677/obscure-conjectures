import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_63_100
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(174,398),(185,409),(191,420),(196,426),(199,431)],[(175,399),(185,410),(191,420),(196,426),(198,431)],[(176,400),(186,411),(192,421),(197,427)],[(176,401),(186,411),(192,421),(196,427)],[(177,402),(186,412),(192,421),(195,427)],[(178,403),(187,413),(193,422),(194,428)],[(179,404),(187,414),(193,422)],[(180,405),(188,415),(192,423)],[(181,406),(189,416),(191,424)],[(181,407),(188,416),(190,423)],[(182,408),(189,417)],[(183,409),(188,418)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 63 100 dataRows=true := by decide +kernel
end A359009.FastCompact235_63_100
