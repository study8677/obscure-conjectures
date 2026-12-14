import ShardedNumBase1155
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def shardData300P07 : List Cut := [(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578),(0,0,578,578)]
theorem shardLen300P07 : shardData300P07.length=26 := rfl
theorem checkedShard300P07 : numericChunkOK 300 252 shardData300P07=true := by decide +kernel
end Recovery1155
