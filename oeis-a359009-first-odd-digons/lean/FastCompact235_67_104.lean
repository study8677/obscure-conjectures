import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_67_104
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(183,406),(190,418),(195,425),(199,430)],[(183,407),(190,418),(195,425),(198,430)],[(184,408),(191,419),(196,426),(197,431)],[(184,409),(191,419),(196,426)],[(185,410),(192,420),(195,427)],[(185,411),(192,420),(194,427)],[(186,412),(192,421),(193,427)],[(187,413),(192,422)],[(187,414),(191,422)],[(188,415),(190,423)],[(188,416),(189,423)],[(188,417)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 67 104 dataRows=true := by decide +kernel
end A359009.FastCompact235_67_104
