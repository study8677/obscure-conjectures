import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow133
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof133 : fastRootRowOK 133 cuts133=true := by decide +kernel
theorem derivedNumericRowProof133 : rootRowOK 133 cuts133=true :=
  (fast_root_rows_eq 133 cuts133) ▸ fastNumericRowProof133
def fastNumericRow133 : CheckedRow := ⟨certified133,derivedNumericRowProof133⟩
end Recovery1155
