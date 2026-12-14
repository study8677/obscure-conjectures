import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow484
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof484 : fastRootRowOK 484 cuts484=true := by decide +kernel
theorem derivedNumericRowProof484 : rootRowOK 484 cuts484=true :=
  (fast_root_rows_eq 484 cuts484) ▸ fastNumericRowProof484
def fastNumericRow484 : CheckedRow := ⟨certified484,derivedNumericRowProof484⟩
end Recovery1155
