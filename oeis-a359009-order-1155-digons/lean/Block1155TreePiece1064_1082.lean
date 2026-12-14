import BlockPower1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid1064_1082 : phaseNode1155_1064_1082.valid (fun j=>rootTable1155[j]!)=true := by
  decide +kernel
theorem leaves1064_1082 : phaseNode1155_1064_1082.leaves=List.range' 1064 18 := by
  decide +kernel
end A359AllOrder
