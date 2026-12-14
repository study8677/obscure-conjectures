import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow539
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof539 : fastRootRowOK 539 cuts539=true := by decide +kernel
theorem derivedNumericRowProof539 : rootRowOK 539 cuts539=true :=
  (fast_root_rows_eq 539 cuts539) ▸ fastNumericRowProof539
def fastNumericRow539 : CheckedRow := ⟨certified539,derivedNumericRowProof539⟩
end Recovery1155
