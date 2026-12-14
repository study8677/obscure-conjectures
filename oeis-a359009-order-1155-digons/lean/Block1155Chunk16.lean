import BlockPower1155
namespace A359AllOrder
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem block1155Chunk16 : ((List.range' 193 12).all blockChecker1155)=true := by decide +kernel
end A359AllOrder
