import FastTree235
import FastFactoredChunks
namespace A359009.FastCompact235_82_107
open Lean.Grind Std Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def dataRows : FastReducedFactored.Rows := [[(194,424),(198,429),(201,433),(204,436),(206,439),(208,441),(210,443),(211,445)],[(195,425),(199,430),(202,434),(205,437),(207,440),(209,442),(210,444)],[(196,426),(200,431),(203,435),(205,438),(207,440),(209,442)],[(197,427),(201,432),(204,436),(206,439),(208,441)],[(198,428),(201,433),(204,436),(206,439),(207,441)],[(198,429),(201,433),(204,436),(206,439)],[(199,430),(202,434),(205,437)],[(200,431),(203,435),(204,438)],[(201,432),(203,436)],[(202,433)],[(201,434)]]
theorem count : dataRows.length=11 := rfl
theorem valid : FastFactoredChunks.checkPrefix s 235 data special 82 107 dataRows=true := by decide +kernel
end A359009.FastCompact235_82_107
