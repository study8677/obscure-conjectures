import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow003
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof003 : fastRootRowOK 3 cuts003=true := by decide +kernel
theorem derivedNumericRowProof003 : rootRowOK 3 cuts003=true :=
  (fast_root_rows_eq 3 cuts003) ▸ fastNumericRowProof003
def fastNumericRow003 : CheckedRow := ⟨certified003,derivedNumericRowProof003⟩
end Recovery1155
