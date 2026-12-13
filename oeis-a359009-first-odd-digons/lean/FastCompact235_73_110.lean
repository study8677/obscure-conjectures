import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_73_110
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(190,418),(195,425),(199,430)],[(191,419),(196,426),(198,431)],[(192,420),(197,427)],[(192,421),(196,427)],[(193,422),(195,428)],[(194,423)],[(193,424)],[(192,425)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 73 110 dataRows=true := by decide +kernel
end A359009.FastCompact235_73_110
