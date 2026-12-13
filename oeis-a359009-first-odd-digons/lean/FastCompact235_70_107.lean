import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_70_107
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(186,412),(192,421),(197,427),(199,432)],[(187,413),(193,422),(198,428)],[(188,414),(194,423),(197,429)],[(188,415),(194,423),(196,429)],[(189,416),(195,424)],[(190,417),(194,425)],[(190,418),(193,425)],[(191,419),(192,426)],[(191,420)],[(190,421)],[(189,422)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 70 107 dataRows=true := by decide +kernel
end A359009.FastCompact235_70_107
