import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_80_105
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(192,420),(197,427),(200,432),(203,435),(205,438),(207,440),(209,442),(211,444)],[(192,421),(197,427),(200,432),(203,435),(205,438),(207,440),(209,442),(210,444)],[(193,422),(197,428),(201,432),(204,436),(206,439),(208,441),(209,443)],[(194,423),(198,429),(201,433),(204,436),(206,439),(208,441)],[(195,424),(199,430),(202,434),(205,437),(207,440)],[(195,425),(199,430),(202,434),(205,437),(206,440)],[(196,426),(200,431),(203,435),(205,438)],[(197,427),(201,432),(204,436)],[(198,428),(202,433),(203,437)],[(198,429),(202,433)],[(199,430),(201,434)],[(200,431)]]
theorem count : dataRows.length=12 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 80 105 dataRows=true := by decide +kernel
end A359009.FastCompact235_80_105
