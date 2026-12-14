import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow320
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof320 : fastRootRowOK 320 cuts320=true := by decide +kernel
theorem derivedNumericRowProof320 : rootRowOK 320 cuts320=true :=
  (fast_root_rows_eq 320 cuts320) ▸ fastNumericRowProof320
def fastNumericRow320 : CheckedRow := ⟨certified320,derivedNumericRowProof320⟩
end Recovery1155
