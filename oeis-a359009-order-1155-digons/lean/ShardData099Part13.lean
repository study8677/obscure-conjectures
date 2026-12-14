import ShardedNumBase1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def shardData099P13 : List Cut := [(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)]
theorem shardLen099P13 : shardData099P13.length=11 := rfl
theorem checkedShard099P13 : numericChunkOK 99 468 shardData099P13=true := by decide +kernel
end Recovery1155
