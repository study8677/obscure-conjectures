import RecoveredRow002
import ShardData002Part00
import ShardData002Part01
import ShardData002Part02
import ShardData002Part03
import ShardData002Part04
import ShardData002Part05
import ShardData002Part06
import ShardData002Part07
import ShardData002Part08
import ShardData002Part09
import ShardData002Part10
import ShardData002Part11
import ShardData002Part12
import ShardData002Part13
import ShardData002Part14
import ShardData002Part15
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem shardRowN002 : fastRootRowOK 2 cuts002=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change numericChunkOK 2 0 cuts002=true
  have e : cuts002=shardData002P00++(shardData002P01++(shardData002P02++(shardData002P03++(shardData002P04++(shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))))))))))) := rfl
  rw [e]
  rw [numericChunk_append1155,checkedShard002P00,shardLen002P00,Bool.true_and]
  change numericChunkOK 2 36 (shardData002P01++(shardData002P02++(shardData002P03++(shardData002P04++(shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))))))))))))=true
  rw [numericChunk_append1155,checkedShard002P01,shardLen002P01,Bool.true_and]
  change numericChunkOK 2 72 (shardData002P02++(shardData002P03++(shardData002P04++(shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))))))))))=true
  rw [numericChunk_append1155,checkedShard002P02,shardLen002P02,Bool.true_and]
  change numericChunkOK 2 108 (shardData002P03++(shardData002P04++(shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))))))))))=true
  rw [numericChunk_append1155,checkedShard002P03,shardLen002P03,Bool.true_and]
  change numericChunkOK 2 144 (shardData002P04++(shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))))))))=true
  rw [numericChunk_append1155,checkedShard002P04,shardLen002P04,Bool.true_and]
  change numericChunkOK 2 180 (shardData002P05++(shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))))))))=true
  rw [numericChunk_append1155,checkedShard002P05,shardLen002P05,Bool.true_and]
  change numericChunkOK 2 216 (shardData002P06++(shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))))))=true
  rw [numericChunk_append1155,checkedShard002P06,shardLen002P06,Bool.true_and]
  change numericChunkOK 2 252 (shardData002P07++(shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))))))=true
  rw [numericChunk_append1155,checkedShard002P07,shardLen002P07,Bool.true_and]
  change numericChunkOK 2 288 (shardData002P08++(shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))))=true
  rw [numericChunk_append1155,checkedShard002P08,shardLen002P08,Bool.true_and]
  change numericChunkOK 2 324 (shardData002P09++(shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))))=true
  rw [numericChunk_append1155,checkedShard002P09,shardLen002P09,Bool.true_and]
  change numericChunkOK 2 360 (shardData002P10++(shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))))=true
  rw [numericChunk_append1155,checkedShard002P10,shardLen002P10,Bool.true_and]
  change numericChunkOK 2 396 (shardData002P11++(shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15)))))=true
  rw [numericChunk_append1155,checkedShard002P11,shardLen002P11,Bool.true_and]
  change numericChunkOK 2 432 (shardData002P12++(shardData002P13++(shardData002P14++(shardData002P15))))=true
  rw [numericChunk_append1155,checkedShard002P12,shardLen002P12,Bool.true_and]
  change numericChunkOK 2 468 (shardData002P13++(shardData002P14++(shardData002P15)))=true
  rw [numericChunk_append1155,checkedShard002P13,shardLen002P13,Bool.true_and]
  change numericChunkOK 2 504 (shardData002P14++(shardData002P15))=true
  rw [numericChunk_append1155,checkedShard002P14,shardLen002P14,Bool.true_and]
  change numericChunkOK 2 540 (shardData002P15)=true
  exact checkedShard002P15
theorem shardRootN002 : rootRowOK 2 cuts002=true :=
  (fast_root_rows_eq _ _) ▸ shardRowN002
def shardNumericRow002 : CheckedRow := ⟨certified002,shardRootN002⟩
end Recovery1155
