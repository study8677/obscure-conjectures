import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_65_102
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(179,402),(188,414),(194,423),(198,429),(199,433)],[(180,403),(188,415),(194,423),(198,429)],[(180,404),(188,415),(194,423),(197,429)],[(181,405),(189,416),(194,424),(196,429)],[(182,406),(189,417),(194,424),(195,429)],[(183,407),(190,418),(194,425)],[(183,408),(190,418),(193,425)],[(184,409),(191,419),(192,426)],[(184,410),(191,419)],[(185,411),(190,420)],[(185,412),(189,420)],[(186,413),(188,421)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 65 102 dataRows=true := by decide +kernel
end A359009.FastCompact235_65_102
