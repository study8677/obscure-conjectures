import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow269
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof269 : fastRootRowOK 269 cuts269=true := by decide +kernel
theorem derivedNumericRowProof269 : rootRowOK 269 cuts269=true :=
  (fast_root_rows_eq 269 cuts269) ▸ fastNumericRowProof269
def fastNumericRow269 : CheckedRow := ⟨certified269,derivedNumericRowProof269⟩
end Recovery1155
