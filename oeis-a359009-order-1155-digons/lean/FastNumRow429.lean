import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow429
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof429 : fastRootRowOK 429 cuts429=true := by decide +kernel
theorem derivedNumericRowProof429 : rootRowOK 429 cuts429=true :=
  (fast_root_rows_eq 429 cuts429) ▸ fastNumericRowProof429
def fastNumericRow429 : CheckedRow := ⟨certified429,derivedNumericRowProof429⟩
end Recovery1155
