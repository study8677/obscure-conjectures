import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_103_116
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(220,454),(221,455),(222,456),(223,457)],[(221,455),(222,456)]]
theorem count : dataRows.length=2 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 103 116 dataRows=true := by decide +kernel
end A359009.FastCompact235_103_116
