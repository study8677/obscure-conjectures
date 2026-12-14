import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow422
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof422 : fastRootRowOK 422 cuts422=true := by decide +kernel
theorem derivedNumericRowProof422 : rootRowOK 422 cuts422=true :=
  (fast_root_rows_eq 422 cuts422) ▸ fastNumericRowProof422
def fastNumericRow422 : CheckedRow := ⟨certified422,derivedNumericRowProof422⟩
end Recovery1155
