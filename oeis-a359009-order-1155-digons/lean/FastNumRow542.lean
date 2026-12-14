import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow542
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof542 : fastRootRowOK 542 cuts542=true := by decide +kernel
theorem derivedNumericRowProof542 : rootRowOK 542 cuts542=true :=
  (fast_root_rows_eq 542 cuts542) ▸ fastNumericRowProof542
def fastNumericRow542 : CheckedRow := ⟨certified542,derivedNumericRowProof542⟩
end Recovery1155
