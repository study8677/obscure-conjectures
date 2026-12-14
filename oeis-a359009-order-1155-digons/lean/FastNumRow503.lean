import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow503
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof503 : fastRootRowOK 503 cuts503=true := by decide +kernel
theorem derivedNumericRowProof503 : rootRowOK 503 cuts503=true :=
  (fast_root_rows_eq 503 cuts503) ▸ fastNumericRowProof503
def fastNumericRow503 : CheckedRow := ⟨certified503,derivedNumericRowProof503⟩
end Recovery1155
