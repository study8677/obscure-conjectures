import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow192
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof192 : fastRootRowOK 192 cuts192=true := by decide +kernel
theorem derivedNumericRowProof192 : rootRowOK 192 cuts192=true :=
  (fast_root_rows_eq 192 cuts192) ▸ fastNumericRowProof192
def fastNumericRow192 : CheckedRow := ⟨certified192,derivedNumericRowProof192⟩
end Recovery1155
