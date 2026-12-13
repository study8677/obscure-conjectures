import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_69_106
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(185,410),(192,420),(197,427),(199,432)],[(186,411),(192,421),(197,427),(198,432)],[(186,412),(192,421),(197,427)],[(187,413),(193,422),(196,428)],[(188,414),(194,423),(195,429)],[(188,415),(194,423)],[(189,416),(193,424)],[(189,417),(192,424)],[(190,418),(191,425)],[(190,419)],[(189,420)],[(188,421)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 69 106 dataRows=true := by decide +kernel
end A359009.FastCompact235_69_106
