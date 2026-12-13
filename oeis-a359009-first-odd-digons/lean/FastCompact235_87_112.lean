import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_87_112
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(202,434),(205,437),(207,440),(209,442),(211,444)],[(203,435),(206,438),(208,441),(210,443)],[(204,436),(206,439),(208,441),(209,443)],[(205,437),(207,440),(208,442)],[(206,438),(207,441)],[(206,439)]]
theorem count : dataRows.length=6 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 87 112 dataRows=true := by decide +kernel
end A359009.FastCompact235_87_112
