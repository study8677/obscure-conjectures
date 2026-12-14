import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow513
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof513 : fastRootRowOK 513 cuts513=true := by decide +kernel
theorem derivedNumericRowProof513 : rootRowOK 513 cuts513=true :=
  (fast_root_rows_eq 513 cuts513) ▸ fastNumericRowProof513
def fastNumericRow513 : CheckedRow := ⟨certified513,derivedNumericRowProof513⟩
end Recovery1155
