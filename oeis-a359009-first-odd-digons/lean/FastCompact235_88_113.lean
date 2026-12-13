import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_88_113
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(204,436),(206,439),(208,441),(210,443),(211,445)],[(205,437),(207,440),(209,442),(210,444)],[(206,438),(208,441),(209,443)],[(206,439),(208,441)],[(207,440)]]
theorem count : dataRows.length=5 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 88 113 dataRows=true := by decide +kernel
end A359009.FastCompact235_88_113
