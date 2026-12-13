import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_84_109
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(197,428),(201,432),(204,436),(206,439),(208,441),(210,443),(211,445)],[(198,429),(201,433),(204,436),(206,439),(208,441),(210,443)],[(199,430),(202,434),(205,437),(207,440),(209,442)],[(200,431),(203,435),(206,438),(208,441)],[(201,432),(204,436),(206,439),(207,441)],[(202,433),(205,437),(206,440)],[(202,434),(205,437)],[(203,435),(204,438)],[(203,436)]]
theorem count : dataRows.length=9 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 84 109 dataRows=true := by decide +kernel
end A359009.FastCompact235_84_109
