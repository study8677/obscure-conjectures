import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow305
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof305 : fastRootRowOK 305 cuts305=true := by decide +kernel
theorem derivedNumericRowProof305 : rootRowOK 305 cuts305=true :=
  (fast_root_rows_eq 305 cuts305) ▸ fastNumericRowProof305
def fastNumericRow305 : CheckedRow := ⟨certified305,derivedNumericRowProof305⟩
end Recovery1155
