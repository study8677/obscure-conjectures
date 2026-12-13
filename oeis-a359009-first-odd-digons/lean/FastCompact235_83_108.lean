import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_83_108
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(196,426),(200,431),(203,435),(205,438),(207,440),(209,442),(211,444)],[(197,427),(201,432),(204,436),(206,439),(208,441),(210,443)],[(197,428),(201,432),(204,436),(206,439),(208,441),(209,443)],[(198,429),(201,433),(204,436),(206,439),(208,441)],[(199,430),(202,434),(205,437),(207,440)],[(200,431),(203,435),(206,438)],[(201,432),(204,436),(205,439)],[(202,433),(204,437)],[(202,434),(203,437)],[(202,435)]]
theorem count : dataRows.length=10 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 83 108 dataRows=true := by decide +kernel
end A359009.FastCompact235_83_108
