import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow411
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof411 : fastRootRowOK 411 cuts411=true := by decide +kernel
theorem derivedNumericRowProof411 : rootRowOK 411 cuts411=true :=
  (fast_root_rows_eq 411 cuts411) ▸ fastNumericRowProof411
def fastNumericRow411 : CheckedRow := ⟨certified411,derivedNumericRowProof411⟩
end Recovery1155
