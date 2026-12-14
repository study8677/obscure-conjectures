import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow372
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof372 : fastRootRowOK 372 cuts372=true := by decide +kernel
theorem derivedNumericRowProof372 : rootRowOK 372 cuts372=true :=
  (fast_root_rows_eq 372 cuts372) ▸ fastNumericRowProof372
def fastNumericRow372 : CheckedRow := ⟨certified372,derivedNumericRowProof372⟩
end Recovery1155
