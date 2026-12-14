import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow367
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof367 : fastRootRowOK 367 cuts367=true := by decide +kernel
theorem derivedNumericRowProof367 : rootRowOK 367 cuts367=true :=
  (fast_root_rows_eq 367 cuts367) ▸ fastNumericRowProof367
def fastNumericRow367 : CheckedRow := ⟨certified367,derivedNumericRowProof367⟩
end Recovery1155
