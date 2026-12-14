import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow223
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof223 : fastRootRowOK 223 cuts223=true := by decide +kernel
theorem derivedNumericRowProof223 : rootRowOK 223 cuts223=true :=
  (fast_root_rows_eq 223 cuts223) ▸ fastNumericRowProof223
def fastNumericRow223 : CheckedRow := ⟨certified223,derivedNumericRowProof223⟩
end Recovery1155
