import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_85_110
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(199,430),(202,434),(205,437),(207,440),(209,442),(211,444)],[(200,431),(203,435),(206,438),(208,441),(210,443)],[(201,432),(204,436),(206,439),(208,441),(209,443)],[(201,433),(204,436),(206,439),(208,441)],[(202,434),(205,437),(207,440)],[(203,435),(206,438)],[(204,436),(205,439)],[(204,437)]]
theorem count : dataRows.length=8 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 85 110 dataRows=true := by decide +kernel
end A359009.FastCompact235_85_110
