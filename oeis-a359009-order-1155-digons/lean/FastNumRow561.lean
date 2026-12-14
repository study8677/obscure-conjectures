import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow561
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof561 : fastRootRowOK 561 cuts561=true := by decide +kernel
theorem derivedNumericRowProof561 : rootRowOK 561 cuts561=true :=
  (fast_root_rows_eq 561 cuts561) ▸ fastNumericRowProof561
def fastNumericRow561 : CheckedRow := ⟨certified561,derivedNumericRowProof561⟩
end Recovery1155
