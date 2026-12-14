import BlockPower1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid1028_1046 : phaseNode1155_1028_1046.valid (fun j=>rootTable1155[j]!)=true := by
  decide +kernel
theorem leaves1028_1046 : phaseNode1155_1028_1046.leaves=List.range' 1028 18 := by
  decide +kernel
end A359AllOrder
