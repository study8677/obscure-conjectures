import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow287
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof287 : fastRootRowOK 287 cuts287=true := by decide +kernel
theorem derivedNumericRowProof287 : rootRowOK 287 cuts287=true :=
  (fast_root_rows_eq 287 cuts287) ▸ fastNumericRowProof287
def fastNumericRow287 : CheckedRow := ⟨certified287,derivedNumericRowProof287⟩
end Recovery1155
