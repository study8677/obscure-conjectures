import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow499
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof499 : fastRootRowOK 499 cuts499=true := by decide +kernel
theorem derivedNumericRowProof499 : rootRowOK 499 cuts499=true :=
  (fast_root_rows_eq 499 cuts499) ▸ fastNumericRowProof499
def fastNumericRow499 : CheckedRow := ⟨certified499,derivedNumericRowProof499⟩
end Recovery1155
