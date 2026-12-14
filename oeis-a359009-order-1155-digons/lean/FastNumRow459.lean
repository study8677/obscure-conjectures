import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow459
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof459 : fastRootRowOK 459 cuts459=true := by decide +kernel
theorem derivedNumericRowProof459 : rootRowOK 459 cuts459=true :=
  (fast_root_rows_eq 459 cuts459) ▸ fastNumericRowProof459
def fastNumericRow459 : CheckedRow := ⟨certified459,derivedNumericRowProof459⟩
end Recovery1155
