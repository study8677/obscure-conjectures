import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow243
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof243 : fastRootRowOK 243 cuts243=true := by decide +kernel
theorem derivedNumericRowProof243 : rootRowOK 243 cuts243=true :=
  (fast_root_rows_eq 243 cuts243) ▸ fastNumericRowProof243
def fastNumericRow243 : CheckedRow := ⟨certified243,derivedNumericRowProof243⟩
end Recovery1155
