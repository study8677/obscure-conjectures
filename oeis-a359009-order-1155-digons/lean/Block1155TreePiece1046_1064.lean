import BlockPower1155
namespace A359AllOrder
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem valid1046_1064 : phaseNode1155_1046_1064.valid (fun j=>rootTable1155[j]!)=true := by
  decide +kernel
theorem leaves1046_1064 : phaseNode1155_1046_1064.leaves=List.range' 1046 18 := by
  decide +kernel
end A359AllOrder
