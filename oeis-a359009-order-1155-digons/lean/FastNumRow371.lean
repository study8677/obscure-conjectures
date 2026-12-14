import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow371
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof371 : fastRootRowOK 371 cuts371=true := by decide +kernel
theorem derivedNumericRowProof371 : rootRowOK 371 cuts371=true :=
  (fast_root_rows_eq 371 cuts371) ▸ fastNumericRowProof371
def fastNumericRow371 : CheckedRow := ⟨certified371,derivedNumericRowProof371⟩
end Recovery1155
