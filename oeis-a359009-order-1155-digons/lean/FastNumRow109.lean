import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow109
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof109 : fastRootRowOK 109 cuts109=true := by decide +kernel
theorem derivedNumericRowProof109 : rootRowOK 109 cuts109=true :=
  (fast_root_rows_eq 109 cuts109) ▸ fastNumericRowProof109
def fastNumericRow109 : CheckedRow := ⟨certified109,derivedNumericRowProof109⟩
end Recovery1155
