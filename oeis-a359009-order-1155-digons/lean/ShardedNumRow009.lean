import RecoveredRow009
import ShardData009Part00
import ShardData009Part01
import ShardData009Part02
import ShardData009Part03
import ShardData009Part04
import ShardData009Part05
import ShardData009Part06
import ShardData009Part07
import ShardData009Part08
import ShardData009Part09
import ShardData009Part10
import ShardData009Part11
import ShardData009Part12
import ShardData009Part13
import ShardData009Part14
import ShardData009Part15
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem shardRowN009 : fastRootRowOK 9 cuts009=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change numericChunkOK 9 0 cuts009=true
  have e : cuts009=shardData009P00++(shardData009P01++(shardData009P02++(shardData009P03++(shardData009P04++(shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))))))))))) := rfl
  rw [e]
  rw [numericChunk_append1155,checkedShard009P00,shardLen009P00,Bool.true_and]
  change numericChunkOK 9 36 (shardData009P01++(shardData009P02++(shardData009P03++(shardData009P04++(shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))))))))))))=true
  rw [numericChunk_append1155,checkedShard009P01,shardLen009P01,Bool.true_and]
  change numericChunkOK 9 72 (shardData009P02++(shardData009P03++(shardData009P04++(shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))))))))))=true
  rw [numericChunk_append1155,checkedShard009P02,shardLen009P02,Bool.true_and]
  change numericChunkOK 9 108 (shardData009P03++(shardData009P04++(shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))))))))))=true
  rw [numericChunk_append1155,checkedShard009P03,shardLen009P03,Bool.true_and]
  change numericChunkOK 9 144 (shardData009P04++(shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))))))))=true
  rw [numericChunk_append1155,checkedShard009P04,shardLen009P04,Bool.true_and]
  change numericChunkOK 9 180 (shardData009P05++(shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))))))))=true
  rw [numericChunk_append1155,checkedShard009P05,shardLen009P05,Bool.true_and]
  change numericChunkOK 9 216 (shardData009P06++(shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))))))=true
  rw [numericChunk_append1155,checkedShard009P06,shardLen009P06,Bool.true_and]
  change numericChunkOK 9 252 (shardData009P07++(shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))))))=true
  rw [numericChunk_append1155,checkedShard009P07,shardLen009P07,Bool.true_and]
  change numericChunkOK 9 288 (shardData009P08++(shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))))=true
  rw [numericChunk_append1155,checkedShard009P08,shardLen009P08,Bool.true_and]
  change numericChunkOK 9 324 (shardData009P09++(shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))))=true
  rw [numericChunk_append1155,checkedShard009P09,shardLen009P09,Bool.true_and]
  change numericChunkOK 9 360 (shardData009P10++(shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))))=true
  rw [numericChunk_append1155,checkedShard009P10,shardLen009P10,Bool.true_and]
  change numericChunkOK 9 396 (shardData009P11++(shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15)))))=true
  rw [numericChunk_append1155,checkedShard009P11,shardLen009P11,Bool.true_and]
  change numericChunkOK 9 432 (shardData009P12++(shardData009P13++(shardData009P14++(shardData009P15))))=true
  rw [numericChunk_append1155,checkedShard009P12,shardLen009P12,Bool.true_and]
  change numericChunkOK 9 468 (shardData009P13++(shardData009P14++(shardData009P15)))=true
  rw [numericChunk_append1155,checkedShard009P13,shardLen009P13,Bool.true_and]
  change numericChunkOK 9 504 (shardData009P14++(shardData009P15))=true
  rw [numericChunk_append1155,checkedShard009P14,shardLen009P14,Bool.true_and]
  change numericChunkOK 9 540 (shardData009P15)=true
  exact checkedShard009P15
theorem shardRootN009 : rootRowOK 9 cuts009=true :=
  (fast_root_rows_eq _ _) ▸ shardRowN009
def shardNumericRow009 : CheckedRow := ⟨certified009,shardRootN009⟩
end Recovery1155
