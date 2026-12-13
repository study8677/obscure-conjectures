import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_67_116
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(187,418)],[(186,419)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 67 116 dataRows=true := by decide +kernel
end A359009.FastCompact235_67_116
