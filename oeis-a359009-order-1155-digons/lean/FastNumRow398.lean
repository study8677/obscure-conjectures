import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow398
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof398 : fastRootRowOK 398 cuts398=true := by decide +kernel
theorem derivedNumericRowProof398 : rootRowOK 398 cuts398=true :=
  (fast_root_rows_eq 398 cuts398) ▸ fastNumericRowProof398
def fastNumericRow398 : CheckedRow := ⟨certified398,derivedNumericRowProof398⟩
end Recovery1155
