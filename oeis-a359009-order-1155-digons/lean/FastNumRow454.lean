import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow454
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof454 : fastRootRowOK 454 cuts454=true := by decide +kernel
theorem derivedNumericRowProof454 : rootRowOK 454 cuts454=true :=
  (fast_root_rows_eq 454 cuts454) ▸ fastNumericRowProof454
def fastNumericRow454 : CheckedRow := ⟨certified454,derivedNumericRowProof454⟩
end Recovery1155
