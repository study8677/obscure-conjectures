import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow445
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof445 : fastRootRowOK 445 cuts445=true := by decide +kernel
theorem derivedNumericRowProof445 : rootRowOK 445 cuts445=true :=
  (fast_root_rows_eq 445 cuts445) ▸ fastNumericRowProof445
def fastNumericRow445 : CheckedRow := ⟨certified445,derivedNumericRowProof445⟩
end Recovery1155
