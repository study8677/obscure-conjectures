import N1155HighRootTable
namespace N1155
open IntCap A359AllOrder
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem checked03 : (List.range' 288 96).all highCombinedCheck = true := by decide +kernel
end N1155
