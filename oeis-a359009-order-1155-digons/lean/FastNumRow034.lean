import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow034
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof034 : fastRootRowOK 34 cuts034=true := by decide +kernel
theorem derivedNumericRowProof034 : rootRowOK 34 cuts034=true :=
  (fast_root_rows_eq 34 cuts034) ▸ fastNumericRowProof034
def fastNumericRow034 : CheckedRow := ⟨certified034,derivedNumericRowProof034⟩
end Recovery1155
