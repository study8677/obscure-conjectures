import BlockPower1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid1136_1155 : phaseNode1155_1136_1155.valid (fun j=>rootTable1155[j]!)=true := by
  decide +kernel
theorem leaves1136_1155 : phaseNode1155_1136_1155.leaves=List.range' 1136 19 := by
  decide +kernel
end A359AllOrder
