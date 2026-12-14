import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow571
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof571 : fastRootRowOK 571 cuts571=true := by decide +kernel
theorem derivedNumericRowProof571 : rootRowOK 571 cuts571=true :=
  (fast_root_rows_eq 571 cuts571) ▸ fastNumericRowProof571
def fastNumericRow571 : CheckedRow := ⟨certified571,derivedNumericRowProof571⟩
end Recovery1155
