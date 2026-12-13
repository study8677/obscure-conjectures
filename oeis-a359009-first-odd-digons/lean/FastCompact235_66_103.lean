import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_66_103
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(181,404),(189,416),(194,424),(198,429),(199,433)],[(182,405),(190,417),(195,425),(198,430)],[(182,406),(190,417),(195,425),(197,430)],[(183,407),(190,418),(195,425),(196,430)],[(183,408),(190,418),(195,425)],[(184,409),(191,419),(194,426)],[(185,410),(192,420),(193,427)],[(185,411),(192,420)],[(186,412),(191,421)],[(186,413),(190,421)],[(187,414),(189,422)],[(188,415)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 66 103 dataRows=true := by decide +kernel
end A359009.FastCompact235_66_103
