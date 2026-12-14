import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow126
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof126 : fastRootRowOK 126 cuts126=true := by decide +kernel
theorem derivedNumericRowProof126 : rootRowOK 126 cuts126=true :=
  (fast_root_rows_eq 126 cuts126) ▸ fastNumericRowProof126
def fastNumericRow126 : CheckedRow := ⟨certified126,derivedNumericRowProof126⟩
end Recovery1155
