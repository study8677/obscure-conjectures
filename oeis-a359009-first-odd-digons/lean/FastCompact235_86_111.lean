import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_86_111
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(201,432),(204,436),(206,439),(208,441),(210,443),(211,445)],[(201,433),(204,436),(206,439),(208,441),(210,443)],[(202,434),(205,437),(207,440),(209,442)],[(203,435),(206,438),(208,441)],[(204,436),(206,439),(207,441)],[(205,437),(206,440)],[(205,438)]]
theorem count : dataRows.length=7 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 86 111 dataRows=true := by decide +kernel
end A359009.FastCompact235_86_111
