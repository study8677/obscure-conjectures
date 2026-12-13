import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_68_117
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable def dataRows : FastReducedFactored.Rows := [[(187,420)]]
theorem count : dataRows.length=1 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 68 117 dataRows=true := by decide +kernel
end A359009.FastCompact235_68_117
