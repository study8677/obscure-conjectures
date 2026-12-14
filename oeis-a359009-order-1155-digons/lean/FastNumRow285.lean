import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow285
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof285 : fastRootRowOK 285 cuts285=true := by decide +kernel
theorem derivedNumericRowProof285 : rootRowOK 285 cuts285=true :=
  (fast_root_rows_eq 285 cuts285) ▸ fastNumericRowProof285
def fastNumericRow285 : CheckedRow := ⟨certified285,derivedNumericRowProof285⟩
end Recovery1155
