import RecoveredRow300
import ShardData300Part00
import ShardData300Part01
import ShardData300Part02
import ShardData300Part03
import ShardData300Part04
import ShardData300Part05
import ShardData300Part06
import ShardData300Part07
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem shardRowN300 : fastRootRowOK 300 cuts300=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change numericChunkOK 300 0 cuts300=true
  have e : cuts300=shardData300P00++(shardData300P01++(shardData300P02++(shardData300P03++(shardData300P04++(shardData300P05++(shardData300P06++(shardData300P07))))))) := rfl
  rw [e]
  rw [numericChunk_append1155,checkedShard300P00,shardLen300P00,Bool.true_and]
  change numericChunkOK 300 36 (shardData300P01++(shardData300P02++(shardData300P03++(shardData300P04++(shardData300P05++(shardData300P06++(shardData300P07)))))))=true
  rw [numericChunk_append1155,checkedShard300P01,shardLen300P01,Bool.true_and]
  change numericChunkOK 300 72 (shardData300P02++(shardData300P03++(shardData300P04++(shardData300P05++(shardData300P06++(shardData300P07))))))=true
  rw [numericChunk_append1155,checkedShard300P02,shardLen300P02,Bool.true_and]
  change numericChunkOK 300 108 (shardData300P03++(shardData300P04++(shardData300P05++(shardData300P06++(shardData300P07)))))=true
  rw [numericChunk_append1155,checkedShard300P03,shardLen300P03,Bool.true_and]
  change numericChunkOK 300 144 (shardData300P04++(shardData300P05++(shardData300P06++(shardData300P07))))=true
  rw [numericChunk_append1155,checkedShard300P04,shardLen300P04,Bool.true_and]
  change numericChunkOK 300 180 (shardData300P05++(shardData300P06++(shardData300P07)))=true
  rw [numericChunk_append1155,checkedShard300P05,shardLen300P05,Bool.true_and]
  change numericChunkOK 300 216 (shardData300P06++(shardData300P07))=true
  rw [numericChunk_append1155,checkedShard300P06,shardLen300P06,Bool.true_and]
  change numericChunkOK 300 252 (shardData300P07)=true
  exact checkedShard300P07
theorem shardRootN300 : rootRowOK 300 cuts300=true :=
  (fast_root_rows_eq _ _) ▸ shardRowN300
def shardNumericRow300 : CheckedRow := ⟨certified300,shardRootN300⟩
end Recovery1155
