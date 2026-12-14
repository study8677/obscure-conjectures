import BlockPower1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid1082_1100 : phaseNode1155_1082_1100.valid (fun j=>rootTable1155[j]!)=true := by
  decide +kernel
theorem leaves1082_1100 : phaseNode1155_1082_1100.leaves=List.range' 1082 18 := by
  decide +kernel
end A359AllOrder
