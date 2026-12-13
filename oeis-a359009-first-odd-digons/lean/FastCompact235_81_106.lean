import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_81_106
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(193,422),(197,428),(200,432),(203,435),(205,438),(207,440),(209,442),(211,444)],[(194,423),(198,429),(201,433),(204,436),(206,439),(208,441),(210,443)],[(194,424),(198,429),(201,433),(204,436),(206,439),(208,441),(209,443)],[(195,425),(199,430),(202,434),(205,437),(207,440),(208,442)],[(196,426),(200,431),(203,435),(206,438),(207,441)],[(197,427),(201,432),(204,436),(206,439)],[(198,428),(202,433),(205,437)],[(198,429),(202,433),(204,437)],[(199,430),(202,434),(203,437)],[(200,431),(202,435)],[(201,432)],[(200,433)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 81 106 dataRows=true := by decide +kernel
end A359009.FastCompact235_81_106
