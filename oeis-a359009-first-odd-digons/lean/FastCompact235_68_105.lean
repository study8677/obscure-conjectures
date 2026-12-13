import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_68_105
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(184,408),(191,419),(196,426),(199,431)],[(185,409),(192,420),(197,427),(198,432)],[(185,410),(192,420),(197,427)],[(186,411),(192,421),(196,427)],[(186,412),(192,421),(195,427)],[(187,413),(193,422),(194,428)],[(187,414),(193,422)],[(188,415),(192,423)],[(189,416),(191,424)],[(189,417),(190,424)],[(189,418)],[(188,419)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 68 105 dataRows=true := by decide +kernel
end A359009.FastCompact235_68_105
