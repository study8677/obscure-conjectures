import RecoveredRow011
import ShardData011Part00
import ShardData011Part01
import ShardData011Part02
import ShardData011Part03
import ShardData011Part04
import ShardData011Part05
import ShardData011Part06
import ShardData011Part07
import ShardData011Part08
import ShardData011Part09
import ShardData011Part10
import ShardData011Part11
import ShardData011Part12
import ShardData011Part13
import ShardData011Part14
import ShardData011Part15
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem shardRowN011 : fastRootRowOK 11 cuts011=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change numericChunkOK 11 0 cuts011=true
  have e : cuts011=shardData011P00++(shardData011P01++(shardData011P02++(shardData011P03++(shardData011P04++(shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))))))))))) := rfl
  rw [e]
  rw [numericChunk_append1155,checkedShard011P00,shardLen011P00,Bool.true_and]
  change numericChunkOK 11 36 (shardData011P01++(shardData011P02++(shardData011P03++(shardData011P04++(shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))))))))))))=true
  rw [numericChunk_append1155,checkedShard011P01,shardLen011P01,Bool.true_and]
  change numericChunkOK 11 72 (shardData011P02++(shardData011P03++(shardData011P04++(shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))))))))))=true
  rw [numericChunk_append1155,checkedShard011P02,shardLen011P02,Bool.true_and]
  change numericChunkOK 11 108 (shardData011P03++(shardData011P04++(shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))))))))))=true
  rw [numericChunk_append1155,checkedShard011P03,shardLen011P03,Bool.true_and]
  change numericChunkOK 11 144 (shardData011P04++(shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))))))))=true
  rw [numericChunk_append1155,checkedShard011P04,shardLen011P04,Bool.true_and]
  change numericChunkOK 11 180 (shardData011P05++(shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))))))))=true
  rw [numericChunk_append1155,checkedShard011P05,shardLen011P05,Bool.true_and]
  change numericChunkOK 11 216 (shardData011P06++(shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))))))=true
  rw [numericChunk_append1155,checkedShard011P06,shardLen011P06,Bool.true_and]
  change numericChunkOK 11 252 (shardData011P07++(shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))))))=true
  rw [numericChunk_append1155,checkedShard011P07,shardLen011P07,Bool.true_and]
  change numericChunkOK 11 288 (shardData011P08++(shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))))=true
  rw [numericChunk_append1155,checkedShard011P08,shardLen011P08,Bool.true_and]
  change numericChunkOK 11 324 (shardData011P09++(shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))))=true
  rw [numericChunk_append1155,checkedShard011P09,shardLen011P09,Bool.true_and]
  change numericChunkOK 11 360 (shardData011P10++(shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))))=true
  rw [numericChunk_append1155,checkedShard011P10,shardLen011P10,Bool.true_and]
  change numericChunkOK 11 396 (shardData011P11++(shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15)))))=true
  rw [numericChunk_append1155,checkedShard011P11,shardLen011P11,Bool.true_and]
  change numericChunkOK 11 432 (shardData011P12++(shardData011P13++(shardData011P14++(shardData011P15))))=true
  rw [numericChunk_append1155,checkedShard011P12,shardLen011P12,Bool.true_and]
  change numericChunkOK 11 468 (shardData011P13++(shardData011P14++(shardData011P15)))=true
  rw [numericChunk_append1155,checkedShard011P13,shardLen011P13,Bool.true_and]
  change numericChunkOK 11 504 (shardData011P14++(shardData011P15))=true
  rw [numericChunk_append1155,checkedShard011P14,shardLen011P14,Bool.true_and]
  change numericChunkOK 11 540 (shardData011P15)=true
  exact checkedShard011P15
theorem shardRootN011 : rootRowOK 11 cuts011=true :=
  (fast_root_rows_eq _ _) ▸ shardRowN011
def shardNumericRow011 : CheckedRow := ⟨certified011,shardRootN011⟩
end Recovery1155
