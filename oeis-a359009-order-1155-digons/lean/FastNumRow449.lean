import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow449
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof449 : fastRootRowOK 449 cuts449=true := by decide +kernel
theorem derivedNumericRowProof449 : rootRowOK 449 cuts449=true :=
  (fast_root_rows_eq 449 cuts449) ▸ fastNumericRowProof449
def fastNumericRow449 : CheckedRow := ⟨certified449,derivedNumericRowProof449⟩
end Recovery1155
