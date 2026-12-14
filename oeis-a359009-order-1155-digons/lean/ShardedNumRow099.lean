import RecoveredRow099
import ShardData099Part00
import ShardData099Part01
import ShardData099Part02
import ShardData099Part03
import ShardData099Part04
import ShardData099Part05
import ShardData099Part06
import ShardData099Part07
import ShardData099Part08
import ShardData099Part09
import ShardData099Part10
import ShardData099Part11
import ShardData099Part12
import ShardData099Part13
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem shardRowN099 : fastRootRowOK 99 cuts099=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change numericChunkOK 99 0 cuts099=true
  have e : cuts099=shardData099P00++(shardData099P01++(shardData099P02++(shardData099P03++(shardData099P04++(shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))))))))))) := rfl
  rw [e]
  rw [numericChunk_append1155,checkedShard099P00,shardLen099P00,Bool.true_and]
  change numericChunkOK 99 36 (shardData099P01++(shardData099P02++(shardData099P03++(shardData099P04++(shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13)))))))))))))=true
  rw [numericChunk_append1155,checkedShard099P01,shardLen099P01,Bool.true_and]
  change numericChunkOK 99 72 (shardData099P02++(shardData099P03++(shardData099P04++(shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))))))))))=true
  rw [numericChunk_append1155,checkedShard099P02,shardLen099P02,Bool.true_and]
  change numericChunkOK 99 108 (shardData099P03++(shardData099P04++(shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13)))))))))))=true
  rw [numericChunk_append1155,checkedShard099P03,shardLen099P03,Bool.true_and]
  change numericChunkOK 99 144 (shardData099P04++(shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))))))))=true
  rw [numericChunk_append1155,checkedShard099P04,shardLen099P04,Bool.true_and]
  change numericChunkOK 99 180 (shardData099P05++(shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13)))))))))=true
  rw [numericChunk_append1155,checkedShard099P05,shardLen099P05,Bool.true_and]
  change numericChunkOK 99 216 (shardData099P06++(shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))))))=true
  rw [numericChunk_append1155,checkedShard099P06,shardLen099P06,Bool.true_and]
  change numericChunkOK 99 252 (shardData099P07++(shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13)))))))=true
  rw [numericChunk_append1155,checkedShard099P07,shardLen099P07,Bool.true_and]
  change numericChunkOK 99 288 (shardData099P08++(shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))))=true
  rw [numericChunk_append1155,checkedShard099P08,shardLen099P08,Bool.true_and]
  change numericChunkOK 99 324 (shardData099P09++(shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13)))))=true
  rw [numericChunk_append1155,checkedShard099P09,shardLen099P09,Bool.true_and]
  change numericChunkOK 99 360 (shardData099P10++(shardData099P11++(shardData099P12++(shardData099P13))))=true
  rw [numericChunk_append1155,checkedShard099P10,shardLen099P10,Bool.true_and]
  change numericChunkOK 99 396 (shardData099P11++(shardData099P12++(shardData099P13)))=true
  rw [numericChunk_append1155,checkedShard099P11,shardLen099P11,Bool.true_and]
  change numericChunkOK 99 432 (shardData099P12++(shardData099P13))=true
  rw [numericChunk_append1155,checkedShard099P12,shardLen099P12,Bool.true_and]
  change numericChunkOK 99 468 (shardData099P13)=true
  exact checkedShard099P13
theorem shardRootN099 : rootRowOK 99 cuts099=true :=
  (fast_root_rows_eq _ _) ▸ shardRowN099
def shardNumericRow099 : CheckedRow := ⟨certified099,shardRootN099⟩
end Recovery1155
