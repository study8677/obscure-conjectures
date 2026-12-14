import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow413
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof413 : fastRootRowOK 413 cuts413=true := by decide +kernel
theorem derivedNumericRowProof413 : rootRowOK 413 cuts413=true :=
  (fast_root_rows_eq 413 cuts413) ▸ fastNumericRowProof413
def fastNumericRow413 : CheckedRow := ⟨certified413,derivedNumericRowProof413⟩
end Recovery1155
