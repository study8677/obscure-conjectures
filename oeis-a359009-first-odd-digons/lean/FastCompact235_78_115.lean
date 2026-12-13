import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_78_115
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(198,428),(199,433)],[(198,429)],[(197,430)]]
theorem count : dataRows.length=3 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 78 115 dataRows=true := by decide +kernel
end A359009.FastCompact235_78_115
