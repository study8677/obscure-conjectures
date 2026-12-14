import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow284
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof284 : fastRootRowOK 284 cuts284=true := by decide +kernel
theorem derivedNumericRowProof284 : rootRowOK 284 cuts284=true :=
  (fast_root_rows_eq 284 cuts284) ▸ fastNumericRowProof284
def fastNumericRow284 : CheckedRow := ⟨certified284,derivedNumericRowProof284⟩
end Recovery1155
